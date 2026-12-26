# SPDX-License-Identifier: MIT
"""只用本地 Lean 4.8 和 Init，在隔离的临时目录重编整条搜索证明。"""
from __future__ import annotations
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DEFAULT_LEAN = Path('lean')
SOURCES = (HERE, ROOT / "models", ROOT / "formal", ROOT, ROOT / "shared",
           ROOT / "diameter", ROOT / "proof", ROOT / "slider")
NO_EXTRA = re.compile(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern)\b")
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
IMPORT = re.compile(r"^\s*import\s+([A-Za-z0-9_.]+)\s*(?:--.*)?$", re.M)


def digest(src: bytes) -> str:
    return hashlib.sha256(src).hexdigest()


def source(name: str) -> Path:
    # 禁止在传入模块名中夹带文件路径。模糊同名时也不猜测。
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
        raise ValueError(name)
    # 归约目录中的 Projection 与本题的模型同名。仅检索本题实际导入的模块。
    directories = SOURCES
    if name == "BeltChoice" or name.startswith("Geo"):
        directories += (ROOT / "reduction",)
    if name.startswith(("Geo", "Tie")) or name in {"SlideParity", "SlideSign", "SlideFinish"}:
        directories += (ROOT / "audit",)
    choices = [folder / (name + ".lean") for folder in directories]
    hits = [item for item in choices if item.is_file()]
    if len(hits) != 1:
        raise RuntimeError(f"{name} 的来源不唯一，找到 {hits}")
    return hits[0]


def take(roots: list[str], sandbox: Path):
    pending = list(roots)
    table = {}
    while pending:
        module = pending.pop()
        if module in table or module == "Init":
            continue
        path = source(module)
        data = path.read_bytes()
        body = data.decode("utf-8-sig")
        bad = NO_EXTRA.search(body)
        if bad:
            raise ValueError(f"{path.name} 出现需人工复核的记号 {bad.group()}")
        sources = set(IMPORT.findall(body)) - {"Init"}
        table[module] = (path, digest(data), sources)
        (sandbox / path.name).write_bytes(data)
        pending.extend(sorted(sources))
    return table


def check(args):
    start = time.monotonic()
    version = subprocess.check_output([args.lean, "--version"], text=True, encoding="utf8")
    print(version.strip(), flush=True)
    if "version 4.8.0," not in version:
        raise RuntimeError("复核使用固定的 Lean 4.8.0")
    # 在本项目的子目录建立纯源码快照。去掉已有 LEAN_PATH，避免加载旧二进制。
    with tempfile.TemporaryDirectory(prefix=".verify-", dir=HERE) as directory:
        sandbox = Path(directory)
        table = take(args.roots, sandbox)
        env = dict(os.environ, LEAN_PATH=str(sandbox))
        manifest = [f"{v[1]}  {v[0].relative_to(ROOT).as_posix()}" for k, v in sorted(table.items())]
        print(f"根模块 {', '.join(args.roots)}，合计 {len(table)} 个模块。", flush=True)
        print("\n".join(manifest), flush=True)

        def one(module):
            result = subprocess.run([args.lean, "-j1", "-o", module + ".olean", module + ".lean"],
                cwd=sandbox, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, encoding="utf-8")
            report = result.stdout
            if result.returncode != 0 or "sorry" in report:
                raise RuntimeError(module + "\n" + report)
            for group in re.findall(r"depends on axioms: \[([^]]*)\]", report):
                extra = {x.strip() for x in group.split(",") if x.strip()} - ALLOWED
                if extra:
                    raise RuntimeError(f"{module} 含其他公理 {extra}")
            return report

        done = set()
        reports = {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            pending = set(table)
            running = {}
            while pending or running:
                ready = sorted(name for name in pending if table[name][2] <= done)
                for name in ready[:args.jobs-len(running)]:
                    running[pool.submit(one, name)] = name
                    pending.remove(name)
                if not running:
                    raise RuntimeError(f"循环依赖 {pending}")
                for future in wait(running, return_when=FIRST_COMPLETED).done:
                    name = running.pop(future)
                    reports[name] = future.result()
                    done.add(name)
                    print(f"通过 {len(done):3d}/{len(table)}  {name}", flush=True)
        for name in sorted(table):
            if reports[name].strip():
                print(reports[name].strip())
        if "BeltResult" in table and "'Belt.hard_family' depends on axioms:" not in reports["BeltResult"]:
            raise RuntimeError("未见最终定理的公理清单")
        changed = [v[0].name for _, v in table.items() if digest(v[0].read_bytes()) != v[1]]
        if changed:
            print("快照形成后发现文件更新，需重查 " + ", ".join(changed))
            return 2
        print(f"全部 {len(table)} 个模块由源码重编通过，公理清单通过，源文件未变。")
        print(f"用时 {time.monotonic()-start:.1f} 秒")
        return 0


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("roots", nargs="*", default=["BeltResult"])
    ap.add_argument("--lean", type=Path, default=DEFAULT_LEAN)
    ap.add_argument("--jobs", type=int, choices=(1, 2), default=2)
    raise SystemExit(check(ap.parse_args()))
