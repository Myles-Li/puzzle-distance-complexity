"""只用 Python 标准库和 Lean 4.8.0 核验曼哈顿紧性问题的布尔调用网络，所有中间件在独立临时目录。"""
from pathlib import Path
import argparse
import hashlib
import json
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
    p.add_argument("--replay", action="store_true", help="从 Lean 逐格导出，并按标准规则逐步回放")
    p.add_argument("--cases", type=int, nargs="+", choices=range(5), default=list(range(5)),
                   help="指定要回放的小例编号，默认为全部五组")
    p.add_argument("--priority-replay", action="store_true", help="回放保留解数的构造所得的初始局面及全部见证")
    p.add_argument("--priority-cases", type=int, nargs="+", choices=range(6), default=list(range(6)),
                   help="指定要回放的严格保数例编号，默认为全部六组")
    p.add_argument("--bonus-replay", action="store_true", help="回放指定最短解和其余全部严格字")
    p.add_argument("--bonus-cases", type=int, nargs="+", choices=range(2), default=list(range(2)),
                   help="指定要回放的附带最短解小例，默认为两组")
    p.add_argument("--table", type=Path, help="保存回放的数值表")
    p.add_argument("--timed", action="store_true", help="核查逐次计量的建表、保底轨迹及显式三次上界")
    p.add_argument("--priority", action="store_true", help="核查严格保数编译、实际方向串及另一最短解")
    p.add_argument("--priority-full", action="store_true", help="进一步核查从短句表和电路表到表示局面的数组及验证器接受数")
    p.add_argument("--named-physical", action="store_true", help="同时核查原始声明名输入的几何构造与最优性")
    p.add_argument("--circuit", action="store_true", help="从有序 NAND 电路起核查计数及三槽编译费用")
    p.add_argument("--count-budget", action="store_true", help="核查计数支路从三槽公式到网络的计费及逐位解码")
    p.add_argument("--count", action="store_true", help="核查三元公式至真实最短方向串计数的全链")
    p.add_argument("--physical", action="store_true", help="同时核查格点布线、逐块编号表和局部门的接合定理")
    p.add_argument("--grid", action="store_true", help="同时核查完整格点布线的接合定理")
    p.add_argument("modules", nargs="*", help="默认检查 MDFBridge、MDFRecover 及 MDFExamples 的完整依赖链")
    args = p.parse_args()
    if args.named_physical:
        args.priority_full = True
    if args.priority_full:
        args.priority = True
    renderers = [args.replay, args.priority_replay, args.bonus_replay]
    if sum(renderers) > 1:
        p.error("不同的移动回放请分开运行")
    if args.table and not any(renderers):
        p.error("--table 需要一项移动回放选项")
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
    with tempfile.TemporaryDirectory(prefix="mdf_check_", dir=ROOT) as dir_name:
        tmp = Path(dir_name)
        env = os.environ.copy()
        env["LEAN_PATH"] = str(tmp)
        def check(name):
            if name == "Init" or name in seen:
                return
            if not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name):
                raise RuntimeError(f"不符合约定的模块名 {name}")
            paths = [ROOT.parent / folder / (name + ".lean")
                     for folder in ("loop", "shared", "diameter", "proof", "models", "certificate",
                                    "reduction", "formal", "landscape", "audit", "slider", ".")]
            # 此处依赖 models/Projection.lean 中的 Parking.project。
            if name == "Projection":
                paths = [ROOT.parent / "models" / "Projection.lean"]
            paths = [p for p in paths if p.is_file()]
            if len(paths) != 1:
                raise RuntimeError(f"找不到唯一源文件 {name}，实际为 {paths}")
            path = paths[0]
            source = path.read_bytes()
            content = source.decode("utf-8-sig")
            for dep in IMPORT.findall(content):
                check(dep)
            seen.add(name)
            for i, line in enumerate(content.splitlines(), 1):
                if BAN.search(line.partition("--")[0]):
                    raise RuntimeError(f"发现需人工复核的代码 {name}:{i} {line}")
            report(f"{path.relative_to(ROOT.parent).as_posix()}  SHA256={hashlib.sha256(source).hexdigest()}")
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
        for module in args.modules or ["MDFExamples"]:
            check(module)
        if args.grid or args.physical or args.replay:
            check("MDFGrid")
            for theorem in ["MDFlow.Input.Grid.provision", "MDFlow.Input.Grid.forward",
                            "MDFlow.Input.Grid.backward"]:
                if theorem not in entries:
                    raise RuntimeError(f"未发现布线定理的公理报告 {theorem}")
        if args.physical:
            check("MDFPhysical")
            for theorem in ["MDFlow.Input.Local.compiled", "MDFlow.Input.Local.forward",
                            "MDFlow.Input.Local.backward", "MDFlow.Input.Local.reconstruct"]:
                if theorem not in entries:
                    raise RuntimeError(f"未发现局部几何定理的公理报告 {theorem}")
        if args.timed:
            check("MDFPrice")
            for theorem in ["MDBudget.Input.correct", "MDBudget.Input.cubic", "MDBudget.Input.wire_ok",
                            "MDBudget.Input.flat_lookup", "MDBudget.Input.walk_val", "MDBudget.Input.trace_ok"]:
                if theorem not in entries:
                    raise RuntimeError(f"未发现建表费用定理的公理报告 {theorem}")
        if args.priority:
            check("MDFPriorityExamples")
            check("MDBPlus")
            for theorem in ["MDFlow.Priority.checks", "MDFlow.Priority.valid", "MDFlow.Priority.fixed",
                            "MDFlow.Priority.wins", "MDFlow.Parsimonious.law",
                            "MDBudget.Priority.certified", "MDBudget.Priority.taken",
                            "MDFlow.Parsimonious.Examples.empty_count",
                            "MDFlow.Parsimonious.Examples.unused_count",
                            "MDFlow.Parsimonious.Examples.impossible_count",
                            "MDBudget.PriorityBoard.total", "MDBudget.PriorityBoard.one_to_one",
                            "MDBudget.PriorityBoard.gap", "MDBudget.PriorityBoard.bonus_count",
                            "MDBudget.PriorityBoard.bonus_inverse"]:
                if theorem not in entries:
                    raise RuntimeError(f"未发现保数或另一最短解定理的公理报告 {theorem}")
        if args.priority_full:
            check("MDFShortRestore")
            check("MDBReport")
            for theorem in ["MDFlow.Short.CNF.parsimonious", "MDBudget.FromShort.compile_ok",
                            "MDBudget.FromShort.inverse", "MDBudget.FromShort.other",
                            "MDBudget.FromShort.output", "MDBudget.FromShort.ordinary",
                            "MDBudget.FromShort.alternate", "MDBudget.FromShort.Examples.zero_one",
                            "MDBudget.FromShort.Examples.empty_zero", "MDBudget.FromShort.Examples.free_four",
                            "MDBudget.FromShort.strict_read", "MDBudget.FromShort.shortest_read",
                            "MDBudget.Marker.strict_inverse", "MDBudget.Marker.shortest_inverse",
                            "MDBudget.Priority.expanded", "MDBudget.Priority.quadratic",
                            "MDBudget.PriorityBoard.charge_bound", "MDBudget.FromShort.measured",
                            "MDBudget.FromCircuit.table_eval", "MDBudget.Named.valid_ok",
                            "MDBudget.Named.same", "MDBudget.Named.table_ok", "MDBudget.Named.outcome",
                            "MDBudget.Named.reject", "MDBudget.Named.timed", "MDBudget.Named.explicit",
                            "MDBudget.Named.decoded", "MDBudget.Named.written",
                            "MDBudget.Named.costed", "MDBudget.Named.answer_unique",
                            "MDBudget.Extra.extend_ok", "MDBudget.Forward.generated",
                            "MDBudget.Named.Examples.exact_four", "MDBudget.Named.Examples.bypass",
                            "MDBudget.PriorityBoard.bare_result", "MDBudget.PriorityBoard.known_result",
                            "MDBudget.PriorityBoard.circuit_inverse", "MDBudget.PriorityBoard.circuit_alternates",
                            "MDBudget.PriorityBoard.grid_count", "MDBudget.PriorityBoard.grid_other",
                            "MDBudget.FromCircuit.count_circuit", "MDBudget.FromCircuit.concrete"]:
                if theorem not in entries:
                    raise RuntimeError(f"未发现显式输入或输出验证定理的公理报告 {theorem}")
        if args.named_physical:
            check("MDFNamedPhysical")
            for theorem in ["MDBudget.Named.ordinary_statement", "MDBudget.Named.known_statement"]:
                if theorem not in entries:
                    raise RuntimeError(f"未发现原始声明所对应的构造定理的公理报告 {theorem}")
        if args.circuit:
            args.count_budget = True
            check("MDFBooleanExamples")
            check("MDFCircuitQuery")
            for theorem in ["MDFlow.Boolean.Circuit.parsimonious", "MDBudget.FromCircuit.compile_ok",
                            "MDBudget.FromCircuit.one_query", "MDBudget.FromCircuit.Sample.nand_count",
                            "MDBudget.FromCircuit.Sample.bare_count"]:
                if theorem not in entries:
                    raise RuntimeError(f"未发现电路计数定理的公理报告 {theorem}")
        if args.count_budget:
            check("MDFAnswerTests")
            for theorem in ["MDBudget.Binary.block_ok", "MDBudget.Bipartite.correct",
                            "MDBudget.Bipartite.polynomial", "MDBudget.Bipartite.expanded",
                            "MDBudget.FromTriple.graph_ok", "MDBudget.FromTriple.correct",
                            "MDBudget.FromTriple.polynomial", "MDBudget.Answer.postprocess",
                            "MDBudget.Answer.oracle_bound", "MDBudget.Answer.Examples.unit_decode"]:
                if theorem not in entries:
                    raise RuntimeError(f"未发现计费与逐位提取定理的公理报告 {theorem}")
        if args.count or args.count_budget:
            check("MDFShortest")
            check("MDFSmallCount")
            for theorem in ["MDFlow.Bip.Source.one_query", "MDFlow.Bip.Source.bit_value",
                            "MDFlow.Bip.Source.from_count", "MDFlow.Bip.Source.count",
                            "MDFlow.Bip.Source.power_sum", "MDFlow.Bip.recover_digit",
                            "MDFlow.Bip.independent_card", "MDFlow.Bip.recover",
                            "MDCalls.BIS.bijection", "MDCalls.BIS.counted", "MDCalls.BIS.known"]:
                if theorem not in entries:
                    raise RuntimeError(f"未发现计数定理的公理报告 {theorem}")
        if any(renderers):
            check("MDFBonusRender" if args.bonus_replay else
                  "MDFPriorityRender" if args.priority_replay else "MDFReplay")
            if "MDFlow.Export.cable_eq" not in entries:
                raise RuntimeError("未发现格点线缓存等价的公理报告")
            if args.bonus_replay:
                from mdf_bonus_replay import replay
                results = replay(lean, tmp, env, args.bonus_cases, report)
            elif args.priority_replay:
                from mdf_priority_replay import replay
                results = replay(lean, tmp, env, args.priority_cases, report)
            else:
                from mdf_replay import replay
                results = replay(lean, tmp, env, args.cases, report)
            if args.table:
                args.table.write_text(json.dumps(results, ensure_ascii=False, indent=2)+"\n",
                                      encoding="utf-8")
    if not args.modules:
        for theorem in ["MDFlow.Input.compile", "MDFlow.Input.wide_backup",
                        "MDFlow.Input.equivalent", "MDFlow.Input.backup", "MDFlow.Input.linear",
                        "MDFlow.Schema.partition", "MDFlow.Schema.route", "MDFlow.Schema.possible",
                        "MDFlow.Valid.widen", "MDFlow.WideValid.erase", "MDFlow.subdivision",
                        "MDFlow.valid_length", "MDFlow.wide_length", "MDFlow.Input.solution",
                        "MDFlow.Input.recover", "MDFlow.Input.accepted", "MDFlow.Input.Examples.sizes"]:
            if theorem not in entries:
                raise RuntimeError(f"未发现必要的公理报告 {theorem}")
    report(f"PASS  modules={len(seen)}  axiom_reports={len(entries)}")
    if args.log:
        args.log.write_text("\n".join(records) + "\n", encoding="utf-8")

if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
