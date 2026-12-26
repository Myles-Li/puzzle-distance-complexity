"""只用 Python 标准库和 Lean 4.8.0 核验标准单位步归约，所有中间件在独立临时目录。"""
from pathlib import Path
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
FALLBACK = Path(__file__).parent / 'lean-local' / 'bin' / 'lean'
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
IMPORT = re.compile(r"^import\s+(\w+)\s*$", re.MULTILINE)
AXIOMS = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", re.MULTILINE)
BAN = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide)\b")

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", default=os.environ.get("LEAN") or
                   (str(FALLBACK) if FALLBACK.exists() else shutil.which("lean")))
    p.add_argument("--log", type=Path, help="写入复核日志")
    p.add_argument("modules", nargs="*", help="默认检查 LoopTranslation、LoopCountPacked、LoopGap 的完整依赖链和 LoopExamples 小例")
    args = p.parse_args()
    if not args.lean:
        raise SystemExit("请用 --lean 指定 Lean 4.8.0 可执行文件。")
    lean = str(Path(shutil.which(args.lean) or args.lean).resolve())
    version = subprocess.check_output([lean, "--version"], text=True, encoding="utf-8").strip()
    if "version 4.8.0," not in version:
        raise SystemExit(f"当前脚本核验的版本为 Lean 4.8.0，实际为 {version}")
    records, seen, entries = [], set(), set()
    def report(line):
        records.append(line)
        print(line, flush=True)
    report(version)
    with tempfile.TemporaryDirectory(prefix="lean_check_", dir=ROOT) as dir_name:
        tmp = Path(dir_name)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmp)
        def check(name):
            if name == "Init" or name in seen:
                return
            if not re.fullmatch(r"Loop[A-Za-z0-9]+", name):
                raise RuntimeError(f"非本目录模块 {name}")
            path = ROOT / (name + ".lean")
            source = path.read_bytes()
            content = source.decode("utf-8-sig")
            for dep in IMPORT.findall(content):
                check(dep)
            seen.add(name)
            for i, line in enumerate(content.splitlines(), 1):
                if BAN.search(line.partition("--")[0]):
                    raise RuntimeError(f"发现需人工复核的代码 {name}:{i} {line}")
            report(f"{path.name}  SHA256={hashlib.sha256(source).hexdigest()}")
            # 只复制源文件，禁止继承原目录中的 olean 缓存。
            (tmp / path.name).write_bytes(source)
            result = subprocess.run([lean, "-j", "1", "-o", name + ".olean", path.name],
                                    cwd=tmp, env=env, text=True, encoding="utf-8",
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            out = result.stdout.strip()
            if out:
                report(out)
            if result.returncode != 0 or "error:" in out or "warning:" in out:
                raise RuntimeError(f"{name} 编译未通过或有警告")
            for theorem, names in AXIOMS.findall(out):
                entries.add(theorem)
                unexpected = {a.strip() for a in names.split(",") if a.strip()} - ALLOWED
                if unexpected:
                    raise RuntimeError(f"{theorem} 有额外公理 {unexpected}")
        for module in args.modules or ["LoopTranslation", "LoopCountPacked", "LoopExamples", "LoopGap"]:
            check(module)
    if not args.modules:
        for theorem in ["LoopLock.graph_distance", "LoopLock.SAT.sat_sound",
                        "LoopLock.SAT.distance_formula", "LoopLock.SAT.packed_optimal",
                        "LoopLock.SAT.packed_threshold", "LoopLock.SAT.pack_size",
                        "LoopLock.Sparse.distance_formula", "LoopLock.Sparse.packed_threshold",
                        "LoopLock.Sparse.packed_optimal", "LoopLock.Sparse.pack_size",
                        "LoopLock.Sharp.strong_distance", "LoopLock.Sharp.packed_first",
                        "LoopLock.Sharp.packed_promise", "LoopLock.Sharp.packed_optimal",
                        "LoopLock.SumGraph.exact_pair", "LoopLock.SumGraph.packed_pair",
                        "LoopLock.Compare.private_first", "LoopLock.Compare.exact_jump",
                        "LoopLock.Compare.packed_count", "LoopLock.Compare.packed_adjacent",
                        "LoopLock.Compare.packed_first", "LoopLock.Compare.compare_size",
                        "LoopLock.Query.oracle_first", "LoopLock.Query.oracle_neighbor",
                        "LoopLock.Query.value_recovers", "LoopLock.Query.oracle_bit",
                        "LoopLock.Query.oracle_twin", "LoopLock.Query.twin_size",
                        "LoopLock.Query.oracle_fixed", "LoopLock.Query.fixed_size",
                        "LoopLock.Normal.canonical_solution", "LoopLock.Normal.all_first",
                        "LoopLock.Counting.solution_count", "LoopLock.Counting.exact_cardinality",
                        "LoopLock.Counting.packed_count", "LoopLock.Counting.packed_known",
                        "LoopLock.Normal.wide_net", "LoopLock.Paper.tiny_card",
                        "LoopLock.Tours.path_cover_identity", "LoopLock.Tours.transfer",
                        "LoopLock.Tours.transfer_gap", "LoopLock.Tours.gap_672"]:
            if theorem not in entries:
                raise RuntimeError(f"未发现必要的公理报告 {theorem}")
    report(f"PASS  modules={len(seen)}  axiom_reports={len(entries)}")
    if args.log:
        args.log.write_text("\n".join(records) + "\n", encoding="utf-8")

if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
