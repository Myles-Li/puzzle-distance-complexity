# SPDX-License-Identifier: MIT
"""在空目录重建 §6–7 的 Lean 4.8.0 证明依赖，并逐个审计有名称的声明。

不复用项目中的任何 .olean 文件，不联网，不安装工具。
用 --list 打印由源码 import 推出的完整拓扑顺序。
用 --save 在本目录写入可比较的 JSON 证据，默认只打印摘要。
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
BUNDLED = Path(__file__).parent / 'lean-local' / 'bin' / 'lean'
REPORT = ROOT / "汉明复核.json"
ALLOWED = frozenset(("propext", "Classical.choice", "Quot.sound"))
HEADER = re.compile(r"^(?:@\[[^]]+\]\s*)?(?:noncomputable\s+)?"
                    r"(theorem|def|abbrev|structure|inductive|instance)\s+([^\s:{(]+)")
AXIOMS = re.compile(r"^'(.+?)' (?:does not depend on any axioms|"
                    r"depends on axioms: \[(.*?)\])$", re.MULTILINE)
FORBID = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|opaque|partial)\b")


def sources(core=False, frame=False, loom=False, grid=False, transfer=False, geo=False, solution=False, tiny=False, meter=False,
            census=False, runs=False, local=False, routes=False, bis=False, budget=False, priority=False, passage=False, weights=False, unrestricted=False, twin=False):
    """按 import 依赖选择上游源码。在约定的目录里不接受同名模块。"""
    allowed, duplicate = {}, {}
    for parent in ("diameter", "slider", "certificate", "proof", "audit", "shared"):
        for path in (ROOT.parent / parent).glob("*.lean"):
            if path.stem in allowed:
                duplicate[path.stem] = allowed[path.stem], path
            allowed[path.stem] = path
    own = sorted(ROOT.glob("Hamming*.lean"))
    if grid or transfer or geo or solution or tiny or meter or census or runs or local or routes or bis or budget or priority or passage or unrestricted or twin:
        # 本项目另有 models/GridTotal.lean。这个证明明确使用 slider/GridTotal.lean。
        extra = ("sparse", "loop") if geo or solution or tiny or census or runs or local or routes or bis or budget or priority or passage or unrestricted or twin else ()
        for parent in ("models", "formal", "landscape", "reduction", ".", *extra):
            for path in (ROOT.parent / parent).glob("*.lean"):
                if path.stem in allowed:
                    # 测地构造引用的是 models/Projection 中的 Parking。
                    if path.stem == "Projection" and parent == "reduction":
                        continue
                    if path.stem == "GridTotal" and parent == "models":
                        continue
                    duplicate[path.stem] = allowed[path.stem], path
                allowed[path.stem] = path
        if twin:
            own = [ROOT / "MDTwinMargin.lean"]
        elif unrestricted:
            own = [ROOT / "MDBUnrestricted.lean"]
        elif passage:
            own = [ROOT / "MDBPassageResult.lean"]
        elif priority:
            own = [ROOT / "MDBReport.lean", ROOT / "MDBRestore.lean"]
        elif budget:
            own = [ROOT / "MDBEngine.lean", ROOT / "MDBHonest.lean", ROOT / "MDBProbe.lean"]
        elif bis:
            own = [ROOT / "MDVLimits.lean", ROOT / "MDBCount.lean", ROOT / "MDVSignal.lean"]
        elif routes:
            own = [ROOT / "MDVScript.lean"]
        elif local:
            own = [ROOT / "MDVBail.lean", ROOT / "MDRoot.lean"]
        elif runs:
            own = [ROOT / "TinyRun.lean"]
        elif census:
            own = [ROOT / "TinyTotal.lean"]
        elif tiny:
            own = [ROOT / "TinyForced.lean"]
        elif solution:
            own = [ROOT / "Tiny24.lean"]
        elif meter:
            own = [ROOT / "GridTime.lean"]
        elif geo:
            own = [ROOT / "GeoSingle.lean", ROOT / "GeoPair.lean"]
        elif transfer:
            own = [ROOT / "GridTransfer.lean"]
        else:
            own = [ROOT / "CompassGrid.lean"]
    elif weights:
        allowed.update({p.stem: p for p in ROOT.glob('MD*.lean')})
        own = [ROOT / 'MDWeightedWords.lean']
    elif loom:
        own = [ROOT / "BeltChoice.lean", ROOT / "LoomMatch.lean"]
    elif frame:
        own = sorted(ROOT.glob("Frame*.lean"))
    elif core:
        # 轻量入口仍接入实际 BoardWalk。只跳过跨几何模块的后段装配。
        own = [ROOT / "HammingRotate.lean"]
        allowed.update({p.stem: p for p in ROOT.glob("Hamming*.lean")})
    allowed.update({p.stem: p for p in own})
    result, visiting = {}, set()

    def include(name):
        if name == "Init" or name in result:
            return
        if name not in allowed or name in visiting:
            raise ValueError(f"未声明的依赖或循环导入 {name}")
        if name in duplicate:
            raise ValueError(f"依赖中有同名模块 {duplicate[name]}")
        visiting.add(name)
        file = allowed[name]
        raw = file.read_bytes()
        text = raw.decode("utf-8-sig")
        if FORBID.search(text):
            raise ValueError(f"请审查 {file.name} 关键字 {FORBID.search(text).group()}")
        deps = re.findall(r"^import\s+(\S+)", text, re.MULTILINE)
        for dep in deps:
            include(dep)
        result[name] = file, raw, deps
        visiting.remove(name)

    for path in own:
        include(path.stem)
    return result


def declarations(text):
    """本目录源码统一使用显式命名空间和首列声明。全称名交 Lean 再核对。"""
    path, sections = [], []
    for row in text.splitlines():
        if row.startswith("section "):
            sections.append(row.split()[1])
            continue
        if row.startswith("namespace "):
            path.append(row.split()[1])
            continue
        if row.startswith("end "):
            if sections and sections[-1] == row.split()[1]:
                sections.pop()
                continue
            if path.pop() != row.split()[1]:
                raise ValueError("命名空间栈不匹配")
            continue
        match = HEADER.match(row)
        if match:
            yield ".".join([*path, match[2]]), match[1]
    if path or sections:
        raise ValueError("命名空间没有关闭")


def run(cwd, args):
    proc = subprocess.run(args, cwd=cwd, env=dict(os.environ, LEAN_PATH=str(cwd)),
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
    if proc.returncode or any(key in proc.stdout for key in ("warning:", "error:", "sorryAx")):
        raise RuntimeError(proc.stdout)
    return proc.stdout.strip()


def replay(lean, ordered):
    report, own = {}, {}
    with TemporaryDirectory(prefix="hamming-", dir=ROOT) as folder:
        temp = Path(folder)
        version = run(temp, [lean, "--version"])
        if "version 4.8.0," not in version:
            raise RuntimeError(f"本回执指定 Lean 4.8.0，当前 {version}")
        for name, (path, data, deps) in ordered.items():
            # 在真正空目录按顺序写入原始字节，不更改换行和编码。
            tmp = temp / path.name
            tmp.write_bytes(data)
            run(temp, [lean, "-j", "1", "-o", name + ".olean", path.name])
            text = data.decode("utf-8-sig")
            report[name] = dict(path=path.relative_to(ROOT.parent).as_posix(),
                                sha256=sha256(data).hexdigest(),
                                imports=deps, lines=len(text.splitlines()))
            if (path.parent == ROOT or name in ('RibbonFrame', 'MDVPiece', 'MDWords', 'MDWell')
                    or name == 'MDBudget' and 'MDBOracle' in ordered):
                own[name] = dict(declarations(text))
                if name in ("TinyForced", "TinyCensus"):
                    # 自动生成的证书只审计最终定理的完整依赖闭包。
                    # 每个子块都是它的依赖，避免逐块重复遍历整张树。
                    key = "Geo.Tiny.Sample." + ("forced" if name == "TinyForced" else "all_paths")
                    report[name]["generated_declarations"] = len(own[name])
                    own[name] = {key: own[name][key]}
                if not own[name]:
                    raise RuntimeError(f"没有找到声明 {path}")
        # 不仅检查文内的重点 #print，还为本目录所有显式有名声明另建检查文件。
        names = [x for module in own.values() for x in module]
        content = "\n".join("import " + n for n in own) + "\n"
        content += "\n".join("#print axioms " + n for n in names) + "\n"
        (temp / "AuditHamming.lean").write_text(content, encoding="utf-8")
        audit = run(temp, [lean, "-j", "1", "AuditHamming.lean"])
        result = {}
        for name, deps in AXIOMS.findall(audit):
            uses = sorted(x.strip() for x in deps.split(",") if x.strip())
            if not ALLOWED.issuperset(uses):
                raise RuntimeError(f"额外公理 {name} {uses}")
            result[name] = uses
        if set(result) != set(names) or len(result) != len(names):
            raise RuntimeError(f"审计条目不一致 {set(names) ^ set(result)}")
        for name, ds in own.items():
            report[name]["declarations"] = {
                key: dict(kind=kind, axioms=result[key]) for key, kind in ds.items()
            }
    kinds = Counter(kind for ds in own.values() for kind in ds.values())
    summary = dict(version=version, external_modules=len(ordered)-len(own),
                   own_modules=len(own), own_lines=sum(report[n]["lines"] for n in own),
                   declarations=len(result), kinds=dict(sorted(kinds.items())),
                   axioms=sorted({item for xs in result.values() for item in xs}))
    return dict(summary=summary, modules=report)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", help="Lean 4.8.0 可执行文件位置")
    parser.add_argument("--list", action="store_true", help="打印编译顺序，不调用 Lean")
    parser.add_argument("--save", action="store_true", help="刷新本目录汉明复核.json")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--core", action="store_true", help="只审计轻量逻辑入口 HammingRotate")
    modes.add_argument("--frame", action="store_true", help="只审计整数主框、端口和拼接")
    modes.add_argument("--loom", action="store_true", help="只审计槽位选择和四阶段交换")
    modes.add_argument("--grid", action="store_true", help="从询问树编译到首步方向的全部依赖")
    modes.add_argument("--transfer", action="store_true", help="构造初始局面、读写移动序列并核对逻辑推导")
    modes.add_argument("--geo", action="store_true", help="两圈绕行、跨带归纳和六步独立回路")
    modes.add_argument("--solution", action="store_true", help="五阶实例的明文解和距离")
    modes.add_argument("--tiny", action="store_true", help="五阶实例及完整的强制展开证书")
    modes.add_argument("--meter", action="store_true", help="从实际走法还原每张表的代价")
    modes.add_argument("--census", action="store_true", help="五阶实例严格区域和方向串的完整计数")
    modes.add_argument("--runs", action="store_true", help="五阶完整计数与 A* 和 IDA* 展开记录")
    modes.add_argument("--local", action="store_true", help="曼哈顿局部调用及反射安装")
    modes.add_argument("--budget", action="store_true", help="曼哈顿归约实表编译与验证器计量")
    modes.add_argument("--twin", action="store_true", help="同时给出经过与避开两条最短解时的有序电路计数")
    modes.add_argument("--unrestricted", action="store_true", help="明文电路、经过指定边的解法计数、任意初始空格的多数判定")
    modes.add_argument("--weights", action="store_true", help="加权分支、多数判定及可选的最短长度核验")
    modes.add_argument("--passage", action="store_true", help="通过指定边的最短解、严格多数、电路实表和分层计数比较")
    modes.add_argument("--priority", action="store_true", help="有序 NAND 电路保数归约、指定最短串和排除计数")
    modes.add_argument("--bis", action="store_true", help="二部独立集计数到真实最短方向串双射")
    modes.add_argument("--routes", action="store_true", help="实际局面中的严格解与网络模式一一对应")
    args = parser.parse_args()
    ordered = sources(args.core, args.frame, args.loom, args.grid, args.transfer, args.geo,
                      args.solution, args.tiny, args.meter, args.census, args.runs, args.local, args.routes, args.bis, args.budget, args.priority, args.passage, args.weights, args.unrestricted, args.twin)
    if args.list:
        for path, _, _ in ordered.values():
            print(path.relative_to(ROOT.parent).as_posix())
        return
    lean = args.lean or (str(BUNDLED) if BUNDLED.exists() else shutil.which("lean"))
    if not lean:
        parser.error("未找到 Lean，请传 --lean 指定 Lean 4.8.0 的完整路径")
    if Path(lean).is_file():
        lean = str(Path(lean).resolve())
    result = replay(lean, ordered)
    if args.save:
        target = (ROOT / "逻辑核验.json" if args.core else
                  ROOT / "主框复核.json" if args.frame else
                  ROOT / "交换复核.json" if args.loom else
                  ROOT / "实盘复核.json" if args.transfer else
                  ROOT / "测地复核.json" if args.geo else
                  ROOT / "五阶距离.json" if args.solution else
                  ROOT / "五阶展开.json" if args.tiny else
                  ROOT / "读回费用.json" if args.meter else
                  ROOT / "五阶完整计数.json" if args.census else
                  ROOT / "五阶搜索复核.json" if args.runs else
                  ROOT / "局部调用复核.json" if args.local else
                  ROOT / "严格路径复核.json" if args.routes else
                  ROOT / "计数双射复核.json" if args.bis else
                  ROOT / "实表归约计费复核.json" if args.budget else
                  ROOT / "两类已知解复核.json" if args.twin else
                  ROOT / "一般局面多数复核.json" if args.unrestricted else
                  ROOT / "加权多数复核.json" if args.weights else
                  ROOT / "最短解通过边复核.json" if args.passage else
                  ROOT / "严格保数归约复核.json" if args.priority else
                  ROOT / "首步复核.json" if args.grid else REPORT)
        target.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n",
                          encoding="utf-8")
    print(json.dumps(result["summary"], ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
