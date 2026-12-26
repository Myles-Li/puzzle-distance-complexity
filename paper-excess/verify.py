# SPDX-License-Identifier: MIT
"""复核两版稿件的结构和阈值算术。可选项重新排版、检查 PDF 或调用 Lean 证明复编。"""
import argparse
from hashlib import sha256
from itertools import product
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
STYLE = "a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3"


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def structure(name):
    path = HERE / (name + ".tex")
    tex = path.read_text(encoding="utf-8")
    for part in (r"\usepackage[preprint]{jmlr2e}", r"\author{}", "pdfauthor={}",
                 r"\bibliography{references}"):
        require(part in tex, (name, "缺少", part))
    for part in (r"\input{", r"\include{", "TODO"):
        require(part not in tex, (name, "应删除", part))
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex))
    require(len(set(labels)) == len(labels), (name, "重复标签"))
    require(not refs - set(labels), (name, "未定义引用", refs-set(labels)))
    bib = (HERE/"references.bib").read_text(encoding="utf-8")
    keys = set(re.findall(r"@\w+\{([^,]+),", bib))
    citations = re.findall(r"\\cite[pt](?:\[[^\]]+\])?\{([^}]+)\}", tex)
    cited = set(key.strip() for row in citations for key in row.split(","))
    require(keys == cited, (name, "参考文献出入", cited ^ keys))
    print(f"{name}: {len(labels)} 个无重复标签，{len(keys)} 条文献，源码 SHA-256 {sha256(path.read_bytes()).hexdigest()}")
    return labels


def price(n):
    return 4*n-2+(n//28)*(2*n-4+4*(n//10))


def scenarios():
    # 对照正文 5 组回放输入的真实子句数、文字数、边长和总距。这里不再重演滑步。
    examples = [(0, 0, 1755, 72616), (1, 0, 2163, 108090), (1, 1, 3251, 241652),
                (2, 2, 4747, 508816), (1, 2, 4339, 427438)]
    ncases = 0
    for m, r, n, M in examples:
        require(n == 1088*r+408*m+1755 and 28*M <= n*n <= 56*M, (m, r, n))
        for a, b in product(range(18), range(1, 301)):
            N = 4*n
            V = N*N
            if 128*a <= b:
                c = a*V//b
                t = c//2
                require(256*t <= V and 2*t <= c < 2*t+2, ("面积", a, b))
            if 16*a <= b:
                S = price(N)+M
                t = a*S//(2*b-4*a)
                require(256*t <= V and a*(S+4*t)//b//2 == t, ("相对", a, b))
            ncases += 1
    return ncases

def strip(u):
    # 独立回放两行矩形。位置按行序编号，字典只保存回路占用的最后两行。
    d = u+2
    cycle = [d*d-i for i in range(d)] + [d*d-2*d+i+1 for i in range(d)]
    home = cycle[0]
    board = dict(zip(cycle[2:], cycle[1:-1]))
    board.update({cycle[1]: cycle[-1], home: home})

    def md(x, y):
        a, b = divmod(x-1, d)
        c, e = divmod(y-1, d)
        return abs(a-c)+abs(b-e)

    total = sum(md(x, y) for x, y in board.items() if y != home)
    require(total == 4+2*u and max(md(x, y) for x, y in board.items()) <= 2, ("矩形", u))
    at = home
    for nxt in cycle[1:]+[home]:
        tile = board[nxt]
        require(tile != home and md(at, nxt) == 1 and md(at, tile)+1 == md(nxt, tile), ("严格", u))
        board[at], board[nxt] = tile, home
        at = nxt
    require(all(x == y for x, y in board.items()), ("复原", u))
    return total


def pairs():
    # 检查用三个局面调节步数的方法。两个公式对应的局面各取一些偶数作为总距离的样本值，与穷举的真假行独立。
    # 若第一个公式不可满足，两行都记作失败两次，即使第二个公式可满足。
    ncases = 0
    totals = {u: strip(u) for u in range(1, 301)}
    for a, b in product(range(1, 18), range(1, 301)):
        for small in (False, True):
            if small and 16*a > b:
                continue
            q, r = (b-2*a, 2) if small else (b, 0)
            D = 3672*2+1755+q+22
            n = 4*D+1
            J = 6*D+(241652+508816)//2+2
            u = q-((J-r) % q)
            M = 12*D+241652+508816+totals[u]
            H = (J+u-r)//q
            require(1 <= u <= q and H >= 1 and M == 2*(q*H+r), ("矩形调节", a, b))
            if small:
                x = q*n
                N = 140*x-3
                P = price(N)
                S = P+M
                L = (S-4)//(2*q)
                require(P == 14*x*(120*x+11) and S == 2*q*L+4, ("环长整除", a, b))
                t = a*L-1
                require(256*t <= N*N and 4*n <= N, ("容量", a, b))
                M = S+4*t
            else:
                t = a*H-1
                require(n+t <= n+a*n*n, ("边长", a, b))
            require(t >= 0 and a*M == 2*b*(t+1), ("偶数超额", a, b))
            for first, second in product((False, True), repeat=2):
                errors = int(not first)+int(not (first and second))
                d = M+2*(t+errors)
                mark = M+a*M//b
                require((d == mark) == (first and not second), ("真值", a, b, first, second))
                require((d == mark+2) == (not first), "上邻距离")
                require((d == mark-2) == (first and second), "下邻距离")
                require(M+2*(t+2) == mark+2, "附带解")
                ncases += 1
    return ncases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="调用本目录 build.py 离线复编两份文稿")
    parser.add_argument("--pdf", action="store_true", help="调用本目录 check_pdf.py 检查两份 PDF")
    parser.add_argument("--sources", action="store_true", help="在完整项目中清点证明模块的源码和摘要")
    parser.add_argument("--lean", metavar="PATH", help="全项目中指定 Lean 4.8 可执行文件并冷编依赖")
    args = parser.parse_args()
    require(sha256((HERE/"jmlr2e.sty").read_bytes()).hexdigest() == STYLE, "样式校验失败")
    require(structure("paper") == structure("paper-zh"), "中英文稿标签顺序不同")
    print(f"核验 {scenarios()} 组面积与相对参数、{pairs()} 组精确比例和真值组合，另逐步回放 300 个矩形严格解。")
    py = [sys.executable, "-B", "-X", "utf8"]
    for name in ("paper", "paper-zh"):
        if args.build:
            subprocess.run(py+["build.py", name+".tex", "--cached"], cwd=HERE, check=True)
        if args.pdf:
            subprocess.run(py+["check_pdf.py", name+".pdf"], cwd=HERE, check=True)
    if args.lean or args.sources:
        script = HERE.parent/"models"/"verify_excess.py"
        require(script.is_file(), "Lean 复核需要完整项目中的 models 与其余证明目录。")
        if args.sources:
            subprocess.run(py+[str(script), "--sources"], cwd=HERE, check=True)
        if args.lean:
            subprocess.run(py+[str(script), "--lean", args.lean, "--c-source"], cwd=HERE, check=True)


if __name__ == "__main__":
    main()

