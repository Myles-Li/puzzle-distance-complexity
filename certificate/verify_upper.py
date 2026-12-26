#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""在空目录中编译指定的 Lean 模块，检查各声明依赖的公理。无需已有的 .olean 文件。"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN_LOCAL = Path(__file__).parent / 'lean-local' / 'bin' / 'lean'
MODULES = (HERE, ROOT / "slider", ROOT / "shared", ROOT / "diameter", ROOT / "audit", ROOT / "proof",
           ROOT / "models", ROOT / "reduction", ROOT / "landscape", ROOT / "formal")
DEFAULT_ROOTS = ["SinglePlan", "RuntimeCheck", "AllGrowth", "SewCost", "ProperChoice"]
ALLOWED = frozenset(("propext", "Quot.sound", "Classical.choice"))
SELECT: dict[str, Path] = {}
PRINTED = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
# 通过单独的查询检查上游模块中的关键声明，保留原始源文件。
EXTRA = {
    "Corner": ("Upper.Corner.stamp_lo", "Upper.Corner.stamp_gate"),
    "ContactTree": ("CutTree.covered", "CutTree.separate"),
    "Corridors": ("Upper.Forge.Field.print", "Upper.Forge.Field.bounded"),
}


def gather(targets: list[str]) -> list[Path]:
    finished: dict[str, Path] = {}
    active: set[str] = set()

    def visit(name: str) -> None:
        if name == "Init" or name in finished:
            return
        if name in active:
            raise RuntimeError(f"{name} 存在循环依赖")
        if not re.fullmatch(r"\w+", name):
            raise ValueError(f"不支持的模块名 {name}")
        options = [base / (name + ".lean") for base in MODULES if (base / (name + ".lean")).is_file()]
        if name in SELECT:
            options = [path for path in options if path == SELECT[name]]
        if len(options) != 1:
            raise RuntimeError(f"无法唯一确定模块 {name} 的源文件，候选文件为 {options!r}")
        src = options[0]
        active.add(name)
        for row in src.read_text(encoding="utf-8-sig").splitlines():
            if row.startswith("import "):
                for dep in row.partition("--")[0].split()[1:]:
                    visit(dep)
        active.remove(name)
        finished[name] = src

    for target in targets:
        visit(target)
    return list(finished.values())


def replay(lean: str, targets: list[str], show: bool) -> dict:
    paths = gather(targets)
    with tempfile.TemporaryDirectory(dir=HERE, prefix="verify-upper-") as work:
        scratch = Path(work)

        def run(*args: str) -> str:
            env = {**os.environ, "LEAN_PATH": str(scratch)}
            result = subprocess.run([lean, *args], cwd=scratch, env=env, text=True,
                                    encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode or "sorryAx" in result.stdout or "warning:" in result.stdout:
                raise RuntimeError(f"Lean 检查未通过，调用参数为 {args!r}\n{result.stdout}")
            return result.stdout.strip()

        version = run("--version")
        if "version 4.8.0" not in version:
            raise RuntimeError(f"本次复核需要 Lean 4.8.0，当前版本为 {version}")
        # 编译前保存源码副本，编译结束后与原始文件逐一对照。
        snapshot = {path: path.read_bytes() for path in paths}
        result = {}
        for index, (path, data) in enumerate(snapshot.items(), 1):
            if show:
                print(f"[{index}/{len(paths)}] {path.name}", flush=True)
            (scratch / path.name).write_bytes(data)
            output = run("-j", "1", "-o", path.stem + ".olean", path.name)
            extra = EXTRA.get(path.stem, ())
            if extra:
                aux = scratch / ("Check_" + path.name)
                aux.write_text(f"import {path.stem}\n" + "".join(
                    f"#print axioms {item}\n" for item in extra), encoding="utf-8")
                output += "\n" + run("-j", "1", aux.name)
            expected = data.count(b"#print axioms") + len(extra)
            current = {}
            for name, ax in PRINTED.findall(output):
                used = frozenset(x.strip() for x in ax.split(",") if x.strip())
                if not used <= ALLOWED:
                    raise RuntimeError(f"声明 {name} 依赖了许可范围以外的公理 {sorted(used - ALLOWED)}")
                current[name] = sorted(used)
            if not expected or len(PRINTED.findall(output)) != expected:
                raise RuntimeError(f"{path.name} 中的公理检查项数与预期不符\n{output}")
            result[path.relative_to(ROOT).as_posix()] = {
                "sha256": hashlib.sha256(data).hexdigest(), "axioms": current,
            }
        stale = [path.name for path, data in snapshot.items() if data != path.read_bytes()]
        if stale:
            raise RuntimeError(f"复核期间下列源文件发生了变化，请重新运行程序。{stale!r}")
    return {"lean": version, "targets": targets, "modules": result}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=str(LEAN_LOCAL) if LEAN_LOCAL.is_file() else "lean", help="Lean 4.8.0 可执行文件的路径")
    parser.add_argument("--report", type=Path, help="将编译记录和公理检查结果保存为 JSON 文件")
    parser.add_argument("--show", action="store_true", help="显示编译进度和当前模块的文件名")
    parser.add_argument("targets", nargs="*", default=DEFAULT_ROOTS, help="要复核的根模块名。省略时使用当前脚本的默认模块列表")
    args = parser.parse_args()
    report = replay(shutil.which(args.lean) or args.lean, args.targets, args.show)
    if args.report:
        args.report.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    mods = report["modules"]
    print(f"复核通过。已编译 {len(mods)} 个 Lean 模块，完成 {sum(len(x['axioms']) for x in mods.values())} 项公理检查。")


if __name__ == "__main__":
    main()
