# SPDX-License-Identifier: MIT
"""逐步复核相邻空格交换、每步曼哈顿增量和两次遍历的编码。坐标从 1 开始。"""
from __future__ import annotations

from itertools import permutations, product
from math import factorial
from random import Random


class Puzzle:
    def __init__(self, n: int, padding: int = 0):
        self.n = n
        self.hole = (n, n)
        # 未访问的格只保存恒等映射，无需存储全部格子。
        self.tiles: dict[tuple[int,int], tuple[int,int]] = {}
        self.padding = padding
        assert padding % 2 == 0
        if padding:
            # 先作长度为奇数的单列循环。其真实可达性由 BasinCycle 证明。
            for row in range(1, padding+1):
                self.tiles[row,1] = (row+1,1)
            self.tiles[padding+1,1] = (1,1)
        self.length = 0
        self.backtrack = None
        self.gain = 1

    def score(self):
        return sum(abs(x-a)+abs(y-b) for (x,y),(a,b) in self.tiles.items())

    def line(self, row: int, col: int):
        i, j = self.hole
        if self.backtrack is not None:
            self.backtrack.append((i,j))
        assert 1 <= row <= self.n and 1 <= col <= self.n
        assert row == i or col == j, (self.hole, row, col)
        di = (row > i) - (row < i)
        dj = (col > j) - (col < j)
        while i != row or j != col:
            pair = (i + di, j + dj)
            home = self.tiles.pop(pair, pair)
            # 生成时每步严格上升，寻找局部极小时沿第二段逆行，每步严格下降。
            old = abs(pair[0]-home[0]) + abs(pair[1]-home[1])
            new = abs(i-home[0]) + abs(j-home[1])
            assert new == old+self.gain, (self.length, (i,j), pair, home)
            self.tiles[i,j] = home
            i, j = pair
            self.length += 1
        self.hole = i, j

    def module(self, a: int, perm: tuple[int,...], *, first: bool):
        # 四条左移数据行 A,B,C,D 和一条右移回程行 Q。
        A, B, C, D, Q = range(a, a+5)
        r = len(perm)
        T = 4*r
        c = 140*r
        if first:
            u, w = 4, self.n-1
            self.line(B, 1)
            self.line(B, u)
        else:
            u, w = 4+2*T+1, self.n-1-2*T
            self.line(A-1, 3)
            self.line(A-1, u)
            self.line(B, u)

        def shift(row: int, side: int, base: int, ticks: int):
            nonlocal u,w
            if self.hole[0] != row:
                # 向右推进一格再切换，避免沿原来的竖步直接返回。
                u += 1
                self.line(self.hole[0], u)
                self.line(row, u)
            for t in range(ticks):
                marks = sorted(base+4*j for i,j in enumerate(perm)
                               if side and t == 2*r + 2*(i-j))
                for _ in range(2):
                    assert self.hole == (row,u)
                    for x in marks:
                        assert self.hole[1]<x and x+1<w
                        self.line(row,x)
                        self.line(row+side,x)
                        self.line(row+side,x+1)
                        self.line(row,x+1)
                    self.line(row,w)
                    self.line(Q,w)
                    self.line(Q,u+1)
                    self.line(row,u+1)
                    u, w = u+1,w-1

        if first:
            shift(B, 1, c, T)              # B 与 C
            self.line(A,u)
            self.line(A,1)
        else:
            shift(B,-1,c-2*T,T)            # B 与 A
            shift(D,-1,c,T)                # D 与 C
            shift(C,0,0,2*T)               # C 单独追上 B
            shift(B,1,c-4*T,T)             # B 与 C 再次交换
            self.line(B,u+1)
            self.line(Q+1,u+1)
            self.line(Q+1,3)

    def build(self, picks):
        m = self.padding
        start_md = self.score()
        self.line(self.n,1)
        for i in reversed(range(len(picks))):
            self.module(m+3+8*i,picks[i],first=True)
        self.line(m+1,1)
        cut = self.length
        # 只读第一轮之后 C 行记住的 B 行标签。
        key = []
        for t,p in enumerate(picks):
            a = m+3+8*t
            C = a+2
            r = len(p)
            for i,j in enumerate(p):
                x = 140*r+4*j
                tag = self.tiles[C,x]
                assert tag == (a+1,144*r+1+4*i), (t,i,j,tag)
                key.append(self.tiles[C,140*r+4*i])
        if m:
            self.backtrack = []
        self.line(m+1,3)
        for i,p in enumerate(picks):
            self.module(m+3+8*i,p,first=False)
        self.line(m+8*len(picks)+1,3)
        result = tuple(sorted(self.tiles.items()))
        assert self.score() == start_md+self.length
        total = self.length
        if m:
            # 从共同起点 S 实走，记录每条梯度下降路径的停点。
            route, self.backtrack = self.backtrack, None
            self.gain = -1
            for pos in reversed(route):
                self.line(*pos)
            self.line(1,1)
            assert self.hole == (1,1)
            assert self.tiles.get((1,2),(1,2)) == (1,2) and self.tiles[2,1] == (2,1)
            assert all(pos == home or pos[0]>m for pos,home in self.tiles.items())
            assert self.score() == start_md+cut-m
            for a,p in enumerate(picks):
                for i,j in enumerate(p):
                    assert self.tiles[m+5+8*a,140*r+4*j] == (m+4+8*a,144*r+1+4*i)
        return tuple(key), result, cut, total, self.score()


def verify(r, bands, samples=None, *, traps=False, extra=0):
    n = max(256*r+extra, 8*bands+2)
    m = 8*((n-2)//8-bands) if traps else 0
    rng = Random(324739)
    known = {}
    reference = None
    if samples is None:
        variants = product(permutations(range(r)), repeat=bands)
    else:
        variants = (tuple(tuple(rng.sample(range(r),r)) for _ in range(bands)) for _ in range(samples))
    for p in variants:
        key, end, cut, length, at_end = Puzzle(n,m).build(p)
        if reference is None:
            reference = end,cut,length
        assert reference == (end,cut,length), (r,bands,p)
        assert known.setdefault(key,p) == p
    if samples is None:
        assert len(known) == factorial(r)**bands
    if traps:
        print(f"n={n}, q={r}, 层数={bands}, 不同局部极小值对应的局面数={len(known)}, 共同起点评分={length+2*m}, "
              f"下降步数={length-cut+m}, 所验停点评分={at_end}, 已复原上方{m}行（除空格）")
    else:
        print(f"n={n}, q={r}, 层数={bands}, 不同中点={len(known)}, 中点步数={cut}, "
              f"全长=曼哈顿={length}, 终点局面唯一")


if __name__ == "__main__":
    verify(1,1)
    verify(2,2)
    verify(3,2)
    verify(4,1)
    verify(5,3,4)
    verify(2,2,traps=True)
    verify(2,2,traps=True,extra=13)
    verify(3,3,4,traps=True)
