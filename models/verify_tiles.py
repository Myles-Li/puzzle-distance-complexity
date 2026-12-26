# SPDX-License-Identifier: MIT
"""逐文件从源码核查方片装配和参数选择。仅依赖 Python 标准库及本地 Lean 4.8。"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE_DIRS = (HERE, ROOT, ROOT/"slider", ROOT/"certificate", ROOT/"shared", ROOT/"proof",
               ROOT/"audit", ROOT/"formal", ROOT/"diameter", ROOT/"reduction", ROOT/"landscape")
PREFERRED_SOURCES = {}
LAST = ("TileRanks", "TileLookup")
EXPECTED = {
    "Tiles.Map.Params.build", "Tiles.Map.Params.size_bound", "Tiles.Map.assemble",
    "Tiles.Map.Verified.valid", "Tiles.Map.Laid.fibers", "Tiles.Map.Laid.center",
    "Tiles.Map.Laid.tails", "Tiles.Map.Verified.actual", "Coarse.solo_divides",
    "Tiles.Map.Params.from_ranks", "Tiles.Map.query_ok", "Tiles.Map.localReader_ok",
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def sources(extras=False, network=False, slide=False, caps=False, drawing=False, formula=False, isolation=False, cached=False, plateau=False, measured=False, reconfiguration=False):
    """按 import 递归解析模块，拒绝歧义，源码与构建图只读一次。"""
    graph = {}
    active = set()

    def visit(name):
        if name == "Init" or name in graph:
            return
        if name in active:
            raise RuntimeError(("循环导入", name))
        active.add(name)
        dst = Path(*name.split(".")).with_suffix(".lean")
        places = [d/dst for d in SOURCE_DIRS if (d/dst).is_file()]
        if name in PREFERRED_SOURCES:
            places = [p for p in places if p == PREFERRED_SOURCES[name]]
        if len(places) != 1:
            raise RuntimeError(("模块不唯一", name, places))
        src = places[0]
        raw = src.read_bytes()
        for module in re.findall(r"^import\s+([.\w]+)", raw.decode("utf-8-sig"), flags=re.M):
            visit(module)
        graph[name] = (src.relative_to(ROOT), dst, raw)
        active.remove(name)

    for top in LAST:
        visit(top)
    if extras:
        visit("TileDegrees")
        visit("TileChartLookup")
    if network:
        visit('TileFrame')
    if slide:
        visit('TileStandard')
    if caps:
        visit('TileCaps')
    if drawing:
        visit('TileScale')
    if formula:
        visit('TileSAT')
    if isolation:
        visit('TileGap')
    if cached:
        visit('TileCached')
    if plateau:
        visit('TilePlateau')
    if measured:
        visit('TileMeasured')
    if reconfiguration:
        visit('TileEscape')
    return graph


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--extras", action="store_true")
    parser.add_argument("--network", action="store_true")
    parser.add_argument("--slide", action="store_true")
    parser.add_argument("--caps", action="store_true")
    parser.add_argument("--drawing", action="store_true")
    parser.add_argument("--formula", action="store_true")
    parser.add_argument("--isolation", action="store_true", help="加入解轨迹逐点和总距离隔离")
    parser.add_argument("--cached", action="store_true", help="加入交口缓存、逐格查印与线性回读费用")
    parser.add_argument("--plateau", action="store_true", help="加入等长平台隔离及连续边替换阈值")
    parser.add_argument("--measured", action="store_true", help="加入七项图层计费和布尔管位表")
    parser.add_argument("--reconfiguration", action="store_true", help="加入最优解图、双公式与并行询问归约和判定上界")
    parser.add_argument("--c-source", action="store_true", help="在临时目录同时生成 C 源并检查入口")
    parser.add_argument("--output", type=Path, default=HERE/"tile-lean.log")
    args = parser.parse_args()
    version = subprocess.check_output([args.lean, "--version"], text=True, encoding="utf-8")
    if args.reconfiguration:
        args.plateau = args.measured = True
    if args.plateau:
        args.isolation = True
    if args.measured:
        args.cached = True
    if args.isolation or args.cached:
        args.formula = True
    if args.formula:
        args.extras = args.network = args.slide = args.caps = args.drawing = True
    graph = sources(args.extras, args.network, args.slide, args.caps, args.drawing, args.formula, args.isolation, args.cached, args.plateau, args.measured, args.reconfiguration)
    if args.network:
        EXPECTED.update({"TileNet.assemble_true", "TileNet.Marking.quiet_board",
                         "TileNet.Frame.assemble", "TileNet.Frame.patterns", "TileNet.Frame.tree_price"})
    if args.slide:
        EXPECTED.update({'TileNet.Frame.standard_bare', 'TileNet.Frame.standard', 'TileNet.Frame.Printed.best',
                         'TileNet.Frame.Promise.standard', 'TileNet.Frame.Printed.thresholds'})
    if args.caps:
        EXPECTED.update({'TileNet.Frame.bounded_bare', 'TileNet.Frame.Printed.length_limit',
                         'TileNet.Frame.capacity', 'TileNet.Frame.bounded'})
    if args.drawing:
        EXPECTED.update({'TileNet.job_ready', 'TileNet.Frame.Site.ready', 'TileNet.Frame.Site.small_of_diagram',
                         'TileNet.Frame.automatic', 'TileNet.Frame.braid_bound', 'TileNet.Frame.Site.span_cap'})
    if args.formula:
        EXPECTED.update({'TileNet.Frame.Site.delivered', 'TileNet.Frame.Site.route_ok', 'TileNet.Memo.run_cost', 'TileNet.Formula.accepts',
                         'TileNet.Formula.certified', 'TileNet.Formula.result', 'TileNet.Formula.guarantee'})
    if args.isolation:
        EXPECTED.update({'TileNet.Separation.barrier', 'TileNet.Separation.all_crossings',
                         'TileNet.Formula.isolated', 'TileNet.Formula.gigantic',
                         'TileNet.Formula.linear_isolation', 'TileNet.Formula.summed',
                         'TileNet.Formula.combined', 'TileNet.Formula.large_instances'})
    if args.cached:
        EXPECTED.update({'TileNet.Replay.verified', 'TileNet.Formula.replay_full',
                         'TileNet.Paint.cost', 'TileNet.Formula.cached', 'TileNet.Formula.cached_ok'})
    if args.plateau:
        EXPECTED.update({'TileNet.Plateau.toll', 'TileNet.Plateau.not_wide', 'TileNet.Formula.band_cut',
                         'TileNet.Plateau.Cut.sharp', 'TileNet.Formula.exact_edit_radius',
                         'TileNet.Formula.neighborhood_barrier', 'TileNet.Formula.plateau'})
    if args.measured:
        EXPECTED.update({'AIG.Frame.Work.counted', 'TileNet.Formula.run', 'TileNet.Formula.charged'})
    if args.reconfiguration:
        EXPECTED.update({'TileNet.Formula.reconfiguration', 'TileNet.Ends.connected_iff',
                         'TileNet.Double.combined', 'TileNet.Double.size', 'TileNet.Ends.criterion',
                         'TileNet.Answers.formula_size', 'TileNet.Answers.minimum', 'TileNet.Answers.raw',
                         'TileNet.Answers.puzzle', 'TileNet.Answers.board_only', 'TileNet.Answers.size',
                         'TileNet.Ends.two_tests', 'TileNet.Ends.either_end', 'TileNet.Ends.all_boards',
                         'TileNet.Ends.connected_cost', 'TileNet.Ends.promised_case',
                         'TileNet.Plateau.existential', 'TileNet.Plateau.two_changes'})
    if args.extras:
        EXPECTED.update({"Tiles.Map.Graph.of_subset", "Tiles.Map.chart_query"})
    seen = set()
    with tempfile.TemporaryDirectory(dir=HERE) as tmp, args.output.open("w", encoding="utf-8") as log:
        def emit(s):
            print(s, file=log, flush=True)
        emit(version.strip())
        emit("仅临时目录加入 LEAN_PATH。源码 SHA-256 和按依赖顺序的检查结果如下。")
        for src, dst, raw in graph.values():
            p = Path(tmp)/dst
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(raw)
            emit(f"{hashlib.sha256(raw).hexdigest()}  {src.as_posix()}")
        for i, (name, (_, dst, _)) in enumerate(graph.items(), 1):
            cmd = [args.lean, "-j", "1", "-o", dst.with_suffix(".olean").as_posix(), dst.as_posix()]
            if args.c_source:
                cmd[1:1] = ["-c", dst.with_suffix(".c").as_posix()]
            run = subprocess.run(cmd, cwd=tmp, env={**os.environ, "LEAN_PATH": tmp},
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, encoding="utf-8")
            print(f"{i}/{len(graph)} {name} exit={run.returncode}", flush=True)
            emit(f"lean {' '.join(cmd[1:])}  exit={run.returncode}")
            if run.stdout.strip():
                emit(run.stdout.strip())
            if run.returncode or "sorryAx" in run.stdout or "declaration uses 'sorry'" in run.stdout:
                raise RuntimeError(run.stdout)
            if args.c_source:
                cfile = Path(tmp)/dst.with_suffix(".c")
                code = cfile.read_bytes()
                emit(f"C {name} {len(code)} 字节")
                if name == "TileSAT" and b'l_TileNet_Formula_puzzle' not in code:
                    raise RuntimeError("缺少公式程序导出符号")
                if name == "TileCached" and b"l_TileNet_Formula_cached" not in code:
                    raise RuntimeError("缺少缓存程序导出符号")
                if name == "TileMeasured" and b"l_TileNet_Formula_run" not in code:
                    raise RuntimeError("缺少布尔管位程序导出符号")
                if name == "TileDouble" and b"l_TileNet_Double_puzzle" not in code:
                    raise RuntimeError("缺少双公式程序导出符号")
                if name == "TileParallel" and b"l_TileNet_Answers_puzzle" not in code:
                    raise RuntimeError("缺少并行询问程序导出符号")
                if name == "TileReadGraph" and b"l_TileNet_Ends_check" not in code:
                    raise RuntimeError("缺少解图判定程序导出符号")
            for decl, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", run.stdout):
                extra = {a.strip() for a in ax.split(",") if a.strip()} - STANDARD
                if extra:
                    raise RuntimeError((decl, extra))
                seen.add(decl)
        if not EXPECTED <= seen:
            raise RuntimeError(("缺少声明", EXPECTED-seen))
        emit(f"通过，{len(graph)} 个源模块，{len(seen)} 项声明的公理输出均在三项基础公理之内。")
    print(args.output)


if __name__ == "__main__":
    main()



