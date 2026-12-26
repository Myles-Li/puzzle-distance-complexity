# SPDX-License-Identifier: MIT
"""核对调用门的走法、移动序列的整数权重、双语稿件和 Lean 证明记录。"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
RED = ROOT / "reduction"
STYLE = "a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3"
FILES = ("paper", "paper-zh")
RECEIPTS = {
    "unrestricted": ("一般局面多数复核.json", "MDBUnrestricted",
                     ("MDBudget.AnyBoard.unrestricted", "MDBudget.AnyBoard.verify_length",
                      "MDBudget.AnyBoard.genuine", "MDBudget.AnyBoard.band",
                      "MDBudget.Weighted.earliest", "MDBudget.Ballot.delivered")),
    "twin": ("两类已知解复核.json", "MDTwinMargin",
             ("MDFlow.Boolean.Twin.ordered", "MDFlow.Boolean.Twin.both",
              "MDFlow.Boolean.Twin.tally", "MDFlow.Boolean.Twin.margin")),
    "passage": ("最短解通过边复核.json", "MDBPassageResult",
                ("MDBudget.Passage.read_mode", "MDBudget.Ballot.correspondence",
                 "MDBudget.Ballot.complete", "MDBudget.Ballot.delivered",
                 "MDBudget.Ballot.majority", "MDBudget.Ballot.truth")),
    "weights": ("加权多数复核.json", "MDWeightedWords",
                ("MDBudget.Digits.bounded", "MDBudget.Weighted.votes_ok",
                 "MDBudget.Weighted.tested", "MDBudget.Weighted.capacity")),
}


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def door():
    """直接枚举严格解允许的调用门访问次序，不依赖构造中的门表生成器。"""
    pos = dict(P=(0, 0), Z=(1, 0), R=(0, 1), Q=(1, 1), I0=(0, -1),
               I1=(1, 2), IR=(2, 0), O0=(-1, 0), O1=(2, 1), OC=(-1, 1))
    start = dict(P="I0", Z="IR", R="Z", Q="I1", O0="P", OC="R", O1="Q")
    ins, outs = frozenset(("I0", "I1", "IR")), frozenset(("O0", "O1", "OC"))

    def dist(x, y):
        return sum(abs(a-b) for a, b in zip(pos[x], pos[y]))

    def visit(tiles, path):
        u = path[-1]
        if u in outs:
            yield tiles, path
            return
        for x, goal in tiles.items():
            if dist(u, x) == 1 and dist(u, goal)+1 == dist(x, goal):
                moved = tiles.copy()
                moved[u] = moved.pop(x)
                yield from visit(moved, path+(x,))

    def solve(tiles, todo, free, history):
        if not todo:
            if all(x == dest for x, dest in tiles.items()):
                yield history
            return
        for u in sorted(todo):
            if u in tiles:
                continue
            for moved, path in visit(tiles, (u,)):
                y = path[-1]
                if y in free:
                    yield from solve(moved, todo-{u}, free-{y}, history+(path,))

    traces = list(solve(start, ins, outs, ()))
    check(len(traces) == len(set(traces)) == 6, traces)
    expected = set()
    n = 13723

    def physical(cell):
        x, y = pos[cell]
        return n-8-y, n-408-x

    for b in range(2):
        u, v = ("Q", "P") if b else ("P", "Q")
        first = (f"I{b}", u, "R", "OC")
        back = ("IR", "Z", u, f"O{b}")
        direct = (f"I{1-b}", v, f"O{1-b}")
        for w in itertools.permutations((first, back, direct)):
            if w.index(first) > w.index(back):
                continue
            expected.add(w)
            steps = [(physical(x), physical(y)) for path in w for x, y in zip(path, path[1:])]
            common = (n-9, n-408)
            for flag, endpoint in enumerate(((n-8, n-408), (n-9, n-409))):
                check(steps.count((endpoint, common)) == (flag == b), (steps, flag))
                check((common, endpoint) not in steps, steps)
    check(set(traces) == expected, traces)
    print("普通调用门有 6 种合法访问次序，空格经过的无向边均与表中相符。")


def truth():
    found = []
    for x, y in itertools.product((0, 1), repeat=2):
        choices = [(b, z) for b, z in itertools.product((0, 1), repeat=2)
                   if (not x or not y or not z) and (x or z) and (y or z)
                   and (b or z) and (not b or not z)]
        check(choices == [(x*y, 1-x*y)], (x, y, choices))
        found.append("H" if choices[0][0] == 0 else "V")
    check(found == list("HHHV"), found)
    n = 136*(16*2+37+31)+123
    check(n == 13723, n)
    print(f"双输入与非门的四种输入对应的边依次为 {' '.join(found)}，网格边长为 {n}。此项仅核对公式，无须生成完整的初始局面。")


def arithmetic():
    """步数上限为 2 时，枚举满足数量上界的所有计数对并核对分支数。"""
    L = 2
    B = 4**L+1
    R = B*B
    s = 4*(L+1)**2
    paths = (1 << (L+1))*4**L*(1 << s)
    check((B+1)*R**L <= 1 << s, "选择字段过短")
    rows = [[(a, t-a) for t in range(4**j+1) for a in range(t+1)] for j in range(L+1)]
    cases = 0
    for table in itertools.product(*rows):
        first = next((i for i, (a, c) in enumerate(table) if a+c), None)
        yes = first is not None and table[first][0] > table[first][1]
        for k in (None, 0, 1, 2, 3):
            accept, avoid = 0, 0
            for j, (a, c) in enumerate(table):
                if k is not None and j != k:
                    a, c = 0, a+c
                q = R**(L-j)
                accept += a*B*q
                avoid += (a+c*(B+1))*q
            check(0 <= accept <= paths and 0 <= avoid <= paths, table)
            actual = accept+(paths-avoid) > paths
            check(actual == (yes and (k is None or first == k)), (table, k))
            cases += 1
    print(f"步数与权重比较通过 {cases} 次检查，涵盖两类解数相等、无解和给定步数有误等情形。")


def structure(name):
    tex = (HERE/(name+".tex")).read_text(encoding="utf-8")
    for marker in (r"\usepackage[preprint]{jmlr2e}", r"\author{}", "pdfauthor={}",
                   r"\bibliography{references}", "MDBUnrestricted", "MDTwinMargin",
                   "136(16v+37q+31)+123", "H_n=", "(n-9,n-409)", "(n-9,n-408)",
                   "4(L+1)^2", "2^v+2N(D)", "1/4,3/4"):
        check(marker in tex, (name, marker))
    check(all(a not in tex for a in (r"\input{", r"\include{", "TODO")), name)
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex))
    check(len(labels) == len(set(labels)) and refs <= set(labels), (name, labels, refs))
    bib = (HERE/"references.bib").read_text(encoding="utf-8")
    keys = set(re.findall(r"@\w+\{([^,]+),", bib))
    cites = re.findall(r"\\cite[pt](?:\[[^\]]+\])?\{([^}]+)\}", tex)
    cited = set(key.strip() for row in cites for key in row.split(","))
    check(keys == cited, (name, keys ^ cited))
    return labels, sorted(keys)


def fingerprint(mode, path, root, expected):
    report = json.loads((RED/path).read_text(encoding="utf-8"))
    info, modules = report["summary"], report["modules"]
    check("version 4.8.0," in info["version"], info)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    check(set(info["axioms"]) <= allowed, info)
    order = subprocess.check_output([sys.executable, "-B", "-X", "utf8",
                                     str(RED/"check_hamming.py"), "--"+mode, "--list"],
                                    encoding="utf-8").splitlines()
    check(order == [d["path"] for d in modules.values()], (mode, "依赖次序不符"))
    check(root in modules, root)
    checked = {"Init"}
    receipts = {}
    for name, item in modules.items():
        source = ROOT/item["path"]
        check(source.stem == name and digest(source) == item["sha256"], item["path"])
        check(set(item["imports"]) <= checked, (name, item["imports"]))
        checked.add(name)
        for key, data in item.get("declarations", {}).items():
            check(key not in receipts, key)
            check(set(data["axioms"]) <= allowed, (key, data))
            receipts[key] = data
    check(len(receipts) == info["declarations"], info)
    check(len(modules) == info["own_modules"]+info["external_modules"], info)
    for key in expected:
        check(receipts[key]["kind"] == "theorem", key)
    print(f"{root} 的核验记录与源码相符，涉及 {len(modules)} 个模块和 {len(receipts)} 项声明。")


def command(*args):
    subprocess.run([sys.executable, "-B", "-X", "utf8", *map(str, args)],
                   cwd=HERE, check=True)


def margin():
    for v in range(10):
        n = 2**v
        for yes in range(n+1):
            m = n+2*yes
            check(n <= m <= 3*n and (2*m > 4*n) == (2*yes > n), (v, yes))
    print("给出两类最短解各一个时，已用 1033 组参数核对比例范围和多数判定结果。")


def package():
    """只列相对路径，便于按相同层级复制到独立目录。"""
    docs = (".gitattributes", "BUILD.md", "README.md", "STYLE-LICENSE", "build.py",
            "check_pdf.py", "jmlr2e.sty", "paper.tex", "paper.pdf", "paper-zh.tex",
            "paper-zh.pdf", "references.bib", "requirements.txt", "verify.py",
            "recompile.log", "recompile-2.log")
    paths = {f"paper-passage/{name}" for name in docs}
    paths.update(("paper-excess/paper.pdf", "paper-excess/paper-zh.pdf",
                  "reduction/check_hamming.py"))
    for mode, (name, _, _) in RECEIPTS.items():
        paths.add("reduction/"+name)
        if mode in ("twin", "unrestricted"):
            paths.update(subprocess.check_output(
                [sys.executable, "-B", "-X", "utf8", str(RED/"check_hamming.py"),
                 "--"+mode, "--list"], encoding="utf-8").splitlines())
    for name in sorted(paths):
        p = Path(name)
        check(not p.is_absolute() and ".." not in p.parts, name)
        print(name)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--files", action="store_true", help="打印两版论文和全部复核依赖相对项目根目录的路径")
    p.add_argument("--demo", action="store_true", help="运行小规模算例并核对稿件结构，跳过 Lean 证明记录")
    p.add_argument("--build", action="store_true", help="使用本地 Tectonic 缓存重新编译中英文稿")
    p.add_argument("--pdf", action="store_true", help="检查两版 PDF")
    p.add_argument("--replay", action="store_true", help="在空目录中分别从源码编译两个根模块")
    p.add_argument("--lean", help="指定 Lean 4.8.0 可执行文件路径")
    args = p.parse_args()
    if args.files:
        package()
        return
    door()
    truth()
    arithmetic()
    margin()
    check(digest(HERE/"jmlr2e.sty") == STYLE, "官方样式指纹不符")
    en, zh = (structure(name) for name in FILES)
    check(en == zh, (en, zh))
    print(f"中英文稿的 {len(en[0])} 个标签和 {len(en[1])} 条参考文献一致。")
    if not args.demo:
        for mode, info in RECEIPTS.items():
            fingerprint(mode, *info)
    for name in FILES:
        if args.build:
            command("build.py", name+".tex", "--cached")
        if args.pdf:
            command("check_pdf.py", name+".pdf")
    if args.replay:
        opt = ["--lean", args.lean] if args.lean else []
        for mode in ("unrestricted", "twin"):
            command(RED/"check_hamming.py", "--"+mode, *opt)


if __name__ == "__main__":
    main()
