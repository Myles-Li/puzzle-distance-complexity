# SPDX-License-Identifier: MIT
"""利用 Lean 导出的格点线路、编号表和调用顺序，逐步核对数字华容道的移动与复原步数。"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import pairwise
import json
from pathlib import Path
import subprocess
import sys

NAMES = ["空公式", "空子句", "正单位句", "矛盾单位句", "同名正负文字"]
PARAMETERS = [(0, 0), (1, 0), (1, 1), (2, 2), (1, 2)]
EXPECTED = [1, 0, 1, 0, 2]


def require(ok, text):
    if not ok:
        raise ValueError(text)


def md(n, p, q):
    """位置编号均从零起算。"""
    return abs(p // n - q // n) + abs(p % n - q % n)


@dataclass
class Gate:
    kind: int
    base: int
    fx: int
    fy: int
    ins: list[int]
    outs: list[int]

    def visit(self, n, channel, mode, order):
        """根据局部入口、模式和首次访问顺序给出经过的核心格和出口。"""
        require(channel not in order, "一个入口被使用了两次")
        k = self.kind
        out = channel
        if k < 2:
            if channel == 2:
                require(mode in order, "返回先于对应调用")
                out = mode
                core = [(1, 0), (mode, mode)]
                if k == 1 and mode:
                    core.append((1, 2))
            elif channel == 0:
                core = [(0, 0)]
                if mode == 0:
                    out = 2
                    core.append((0, 1))
            else:
                core = [(1, 2)] if k == 1 else []
                if k == 0 or mode == 1:
                    core.append((1, 1))
                if mode == 1:
                    out = 2
                    core.append((0, 1))
        elif k == 2:
            require(channel == len(order), "时序门访问次序错误")
            core = [(0, 0)]
        else:
            # 交叉器的两次访问都只能沿原通道离开。
            first = order[0] if order else channel
            if channel == 0:
                core = [(0, 1), (0, 0) if first else (1, 1), (1, 0)]
            else:
                core = [(0, 0), (1, 0) if first else (0, 1), (1, 1)]
        order.append(channel)
        return [self.base + self.fx*x + n*self.fy*y for x, y in core] + [self.outs[out]]


class Instance:
    def check_parameters(self):
        require(PARAMETERS[self.k] == (self.m, self.r), "文字与子句出现次数不符")
        require(self.T == 6*self.r + 2*self.m + 9 and self.C == 2*self.r + self.m + 3,
                "调用门或时序门个数不符")

    def __init__(self, lines):
        self.lines = iter(lines)
        self.k, = self.row(10)
        self.m, self.r, n, self.T, self.C, self.L, self.X = self.row(0)
        self.n = n
        self.check_parameters()
        require(self.L == 3*self.T + 2*self.C + 1 and self.X+self.L <= self.L*self.L,
                "导线或交叉器个数不符")
        require(n == 136*(self.T+self.C) + 123, "边长不符")
        # 根输出的标签走向根输入。(1,1) 是归位的起隔离作用的数字块。
        self.stock = {1: n, n+1: n+1}
        self.inputs = {}
        self.gates = []
        self.guards = []
        for i in range(self.T + self.C + self.X):
            kind, x, y, fx, fy = self.row(1)
            if kind == 1:
                self.guards.append(i)
            require((0 <= kind <= 1) if i < self.T else
                    (kind == 2 if i < self.T+self.C else kind == 3), "门类型排列不符")
            ins, outs, core, flat = [self.row(t) for t in range(2,6)]
            require(len(ins) == len(outs) == (3 if kind < 2 else 2), "端口个数不符")
            src, dst = flat[::2], flat[1::2]
            require(len(src) == len(dst) == len(core)+len(ins), "局部编号表大小错误")
            require(set(src) == set(core + outs) and set(dst) == set(core + ins),
                    "局部编号表的来源或目标不符")
            for a, b in zip(src, dst):
                self.add(a, b)
            self.gates.append(Gate(kind, y*n+x, 1-2*fx, 1-2*fy, ins, outs))
            for j, p in enumerate(ins):
                require(p not in self.inputs, "门入口位置重叠")
                self.inputs[p] = (i, j)
        require(len(self.guards) == 1, "保底门数量不符")
        self.roads = {}
        total = 0
        # 每条原线都穿过 y=31 的接线边界两次。独立读回原线两列。
        columns = []
        start_col = None
        for _ in range(self.L + 2*self.X):
            cells = self.row(6)
            require(len(cells) >= 2 and cells[0] not in self.roads, "导线为空或重复")
            self.roads[cells[0]] = cells
            if cells[0] // n < 32:
                require(start_col is None, "上一条原线尚未结束")
                x = next(p % n for p in cells if p // n == 31)
                require(x % 17 == 0, "输出端列号未对齐")
                start_col = x // 17
            if cells[-1] // n < 32:
                require(start_col is not None, "找不到原线的起点")
                x = next(p % n for p in reversed(cells) if p // n == 31)
                require(x % 17 == 0, "输入端列号未对齐")
                columns.append((start_col, x // 17))
                start_col = None
            for a, b in pairwise(cells):
                require(md(n, a, b) == 1, "导线不连续")
                self.add(b, a)
                total += 1
        require(set(self.stock) == set(self.stock.values()), "编号表没有形成置换")
        require(0 not in self.stock, "左上原空格意外有数字块")
        self.M = sum(md(n, p, q) for p,q in self.stock.items())
        require(self.M == 2 + 8*(self.T+self.X) + 4*self.C + total, "曼哈顿总和不符")
        self.moved = sum(p != q for p, q in self.stock.items())
        require(start_col is None and len(columns) == self.L, "原线条数不符")
        require(len({x for c in columns for x in c}) == 2*self.L, "原线列重叠")
        # 直接根据 U 形布线的块数求和。交叉器两线合计多两格和两段。
        blocks = sum(2*p + abs(p-q) + 1 for p, q in columns)
        cable_mass = 79 + 338*self.T - 2 + 162*self.C + 17*blocks - self.L
        require(total == cable_mass, "用原线列号算出的导线代价不符")
        require(self.M-self.moved == 1 + self.T + self.C + 2*self.X, "移动距离为二的数字块数量不符")

    def add(self, p, q):
        require(0 <= p < self.n*self.n and 0 <= q < self.n*self.n, "坐标越界")
        require(p not in self.stock, "重复初始位置")
        require(md(self.n, p, q) <= 2, "单个数字块的曼哈顿距离超过二")
        self.stock[p] = q

    def row(self, tag):
        fields = json.loads(next(self.lines))
        require(fields[0] == tag, f"期望行标 {tag}，实际为 {fields[0]}")
        return fields[1:]

    def path(self, modes, trace):
        """导线和门交替执行，核对实际走法投影到 Lean 的每个原始入口。"""
        order = [[] for _ in self.gates]
        left = set(self.roads)
        low = []
        cur = 1
        yield cur
        while True:
            require(cur in left, "重复或缺失导线")
            left.remove(cur)
            way = self.roads[cur]
            yield from way[1:]
            p = way[-1]
            if p == self.n:
                break
            i, j = self.inputs[p]
            g = self.gates[i]
            if g.kind != 3:
                low.append(p)
            part = g.visit(self.n, j, modes[i] if g.kind < 2 else 0, order[i])
            yield from part
            cur = part[-1]
        require(not left and all(len(q) == len(g.ins) for q,g in zip(order,self.gates)),
                "导线或端口未覆盖")
        require(low == trace, "原始输入端口序列与 Lean 输出不同")
        yield 0

    def replay(self, guard, modes, trace):
        """交换使用旋转后的标准编号，标签和位置都从一开始，空格号为 n²。"""
        n = self.n
        N = n*n
        require(len(modes) == self.T and modes[self.guards[0]] == guard, "门模式数量不符")
        require(len(trace) == self.L-1, "原轨迹长度不符")
        # 把原始零基序号 p 变成半转后的一基序号 N-p，未列出的格子均归位。
        board = {N-p: N-z for p,z in self.stock.items()}
        board[N] = N
        at, cost, bad = N, 0, 0
        for p in self.path(modes, trace):
            nxt = N-p
            require(1 <= nxt <= N and md(n, at-1, nxt-1) == 1, "非相邻滑步")
            tile = board.get(nxt, nxt)
            require(tile != N and board[at] == N, "空格状态错误")
            delta = md(n, tile-1, at-1) - md(n, tile-1, nxt-1)
            require(abs(delta) == 1, "曼哈顿差值不是一")
            bad += int(delta > 0)
            board[at], board[nxt] = tile, N
            at = nxt
            cost += 1
        require(at == N and all(p == q for p,q in board.items()), "尚未复原")
        require(cost == self.M + 2*guard and bad == guard, "步数或远离目标的次数错误")
        return cost

    def check(self):
        lengths = []
        for j in range(1+EXPECTED[self.k]):
            guard, *modes = self.row(7)
            require(guard == (j == 0), "保底解与满足解次序不符")
            lengths.append(self.replay(guard, modes, self.row(8)))
        require(not self.row(9), "末行有额外字段")
        return dict(case=self.k, formula=NAMES[self.k], m=self.m, r=self.r, T=self.T, C=self.C,
                    L=self.L, X=self.X, n=self.n, moved=self.moved, M=self.M,
                    backup=lengths[0], tight=lengths[1:])


def replay(lean, tmp, env, cases, report):
    """运行隔离目录中的 Lean 原稿。只读逐行数据，不读旧的演示数据。"""
    cmd = [lean, "-j", "1", "--run", "MDFReplay.lean", *map(str, cases)]
    results = []
    with subprocess.Popen(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE) as proc:
        try:
            for k in cases:
                result = Instance(proc.stdout).check()
                require(result["case"] == k, "Lean 输出的小例次序不符")
                report(json.dumps(result, ensure_ascii=False, separators=(",", ":")))
                results.append(result)
            tail = proc.stdout.read()
            require(not tail.strip() and proc.wait() == 0, "Lean 导出异常")
        except BaseException:
            if proc.poll() is None:
                proc.terminate()
            raise
    return results


if __name__ == "__main__":
    # 默认入口与所有证明的复编脚本共用同一套模块选择和源文件核查。
    script = Path(__file__).resolve().with_name("verify_mdf.py")
    raise SystemExit(subprocess.call([sys.executable, "-B", "-X", "utf8", str(script),
                                      "--replay", *sys.argv[1:]]))



