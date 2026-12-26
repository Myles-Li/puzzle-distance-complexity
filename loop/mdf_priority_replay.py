# SPDX-License-Identifier: MIT
"""用优先次序网络的实际布局和实表，对照严格方向串、满足赋值与保底字。"""
from __future__ import annotations

from itertools import product
import json
from pathlib import Path
import subprocess
import sys

from mdf_replay import Instance, require

# 原子下标从零起算。对子句直接检查三个位置，避免借用 Lean 的判定值。
DATA = [
    ("空公式", 0, []),
    ("未使用变量", 1, []),
    ("同一文字三次", 1, [[(0, 1)] * 3]),
    ("正负矛盾", 1, [[(0, 0)] * 3, [(0, 1)] * 3]),
    ("正负混合恒真", 1, [[(0, 1), (0, 0), (0, 0)]]),
    ("两个变量且首个重复", 2, [[(0, 1), (0, 1), (1, 1)]]),
]


class PriorityInstance(Instance):
    def check_parameters(self):
        self.title, v, clauses = DATA[self.k]
        self.v = v
        require((self.m, self.r) == (len(clauses), v), "子句或变量数错误")
        require(self.T == 6*v + 2*self.m + 1 and self.C == 5*(2*v+self.m),
                "优先次序门数量不符")
        require(self.n == 2176*v + 952*self.m + 259, "优先次序构造中的边长不符")
        self.expected = {x for x in product((0, 1), repeat=v)
                         if all(any(x[i] == b for i, b in row) for row in clauses)}
        self.strict_words = set()
        self.assignments = set()

    def path(self, modes, trace):
        """按空格移动方向存储每一个字，严格比较完整字节串。"""
        # 已把标准局面旋转半周。内部坐标的正横、负横、正纵、负纵对应左、右、上、下。
        d = {1: 0, -1: 1, self.n: 2, -self.n: 3}
        prev = 0
        path = bytearray()
        for cell in super().path(modes, trace):
            path.append(d[cell-prev])
            prev = cell
            yield cell
        self.current = bytes(path)

    def check(self):
        require(self.guards == [0], "保底门不在第一位")
        require(32*self.M <= self.n**2 <= 66*self.M, "面积与曼哈顿总和不符")
        lengths = []
        for j in range(1+len(self.expected)):
            guard, *modes = self.row(7)
            require(guard == (j == 0), "保底解与严格解次序错误")
            length = self.replay(guard, modes, self.row(8))
            require(len(self.current) == length, "方向串记录长度错误")
            lengths.append(length)
            if guard:
                require(not any(modes[1:2*self.v+1]), "保底赋值错误")
                continue
            bits = tuple(modes[1:2*self.v+1:2])
            require(all(modes[2*i+2] == 1-b for i, b in enumerate(bits)), "变量对不互补")
            require(bits in self.expected and bits not in self.assignments, "赋值错误或重复")
            require(self.current not in self.strict_words, "方向串重复")
            self.assignments.add(bits)
            self.strict_words.add(self.current)
        require(not self.row(9), "多余记录")
        require(self.assignments == self.expected, "有遗漏赋值")
        return dict(case=self.k, formula=self.title, v=self.v, m=self.m, T=self.T, C=self.C,
                    L=self.L, X=self.X, n=self.n, moved=self.moved, M=self.M,
                    backup=lengths[0], strict=lengths[1:], different=len(self.strict_words),
                    assignments=sorted(self.assignments))


def replay(lean, tmp, env, cases, report):
    """每组数据按顺序读入，核查后释放，完整方向串只在该组内保存。"""
    cmd = [lean, "-j", "1", "--run", "MDFPriorityRender.lean", *map(str, cases)]
    results = []
    with subprocess.Popen(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE) as proc:
        try:
            for k in cases:
                result = PriorityInstance(proc.stdout).check()
                require(result["case"] == k, "输出顺序错误")
                results.append(result)
                report(json.dumps(result, ensure_ascii=False, separators=(",", ":")))
            require(not proc.stdout.read().strip() and proc.wait() == 0, "导出异常")
        except BaseException:
            if proc.poll() is None:
                proc.terminate()
            raise
    return results


if __name__ == "__main__":
    script = Path(__file__).resolve().with_name("verify_mdf.py")
    raise SystemExit(subprocess.call([sys.executable, "-B", "-X", "utf8", str(script),
                                      "--priority-replay", *sys.argv[1:]]))
