#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""逐步核对数字华容道中的多条最短路径。它们从相同的初始排列出发，经过不同的中间局面，再到达同一终点。默认检查全部四条路径。"""
from __future__ import annotations

import argparse
from array import array
from math import factorial
from random import Random


def require(ok, info):
    if not ok:
        raise AssertionError(info)


def lengths(n, q):
    # 按每圈的步数 2(w-u)-1+2(Q-X)+2m 分别求和，再与实际移动次数核对。
    cut = 16*n*q*q - 128*q**3 - 12*q*q + 6*q + 2*n - 2
    total = 96*n*q*q - 4608*q**3 - 336*q*q + 30*q + 2*n
    return cut, total


class Board:
    def __init__(self, n, q):
        self.n, self.q = n, q
        # 行号、列号从 1 开始。数组按行依次编号，从 0 开始，最后一个编号表示空格。
        self.blank = n*n - 1
        self.cells = array('I' if self.blank < 2**32 else 'Q', range(n*n))
        self.pos = n, n
        self.steps = 0

    def index(self, row, col):
        return (row-1)*self.n + col-1

    def line(self, row, col, *, retract=False):
        n, a = self.n, self.cells
        r, c = self.pos
        require(1 <= row <= n and 1 <= col <= n and (row == r or col == c),
                ('空格的移动越界或不沿同一行、同一列', (r, c), (row, col)))
        x = self.index(r, c)
        y = self.index(row, col)
        delta = (1 if x < y else -1) * (1 if r == row else n)
        blank = self.blank
        require(a[x] == blank, ('空格位置与数组记录不符', r, c, a[x]))
        if retract:
            require(abs(x-y) == abs(delta), ('回撤时空格只能移动一步', x, y))
        for v in range(x + delta, y + delta, delta):
            home = a[v]
            # 每一步将相邻的数字块从 v 移入空格 x。
            # 除回撤外，每步都应使曼哈顿距离增加一。若空格沿正方向移动，数字块在该轴上的坐标应不大于原坐标。
            diff = (v % n - home % n) if r == row else (v // n - home // n)
            if home == blank or (delta * diff > 0) != retract:
                raise AssertionError(('数字块的曼哈顿距离变化与预期不符', self.steps, x, v, home))
            a[x], a[v] = home, blank
            x = v
            self.steps += 1
        self.pos = row, col

    def band(self, k, perm, first):
        q = self.q
        A, B, C, D, Q = range(3+8*k, 8+8*k)
        if first:
            require(self.pos == (A+6, 1), ('第一次进入水平带时的空格位置不符', self.pos))
            u, w = 4, self.n-1
            self.line(B, 1)
            self.line(B, u)
        else:
            require(self.pos == (A-2, 3), ('第二次进入水平带时的空格位置不符', self.pos))
            u, w = 5+8*q, self.n-1-8*q
            self.line(A-1, 3)
            self.line(A-1, u)
            self.line(B, u)

        def jump(new):
            nonlocal u
            u += 1
            self.line(self.pos[0], u)
            self.line(new, u)

        def stage(X, Y, base, ticks):
            nonlocal u, w
            plan = [[] for _ in range(ticks)]
            if base is not None:
                for i, j in enumerate(perm):
                    t = 2*(q+i-j)
                    require(2 <= t <= ticks-2, ('绕行的轮次超出范围', i, j, t))
                    plan[t].append(base+4*j)
            for marks in plan:
                marks.sort()
                require(all(x+4 <= y for x, y in zip(marks, marks[1:])), ('相邻绕行列的间距不足四格', marks))
                # 同一轮内，空格连续绕行两圈，两圈都在相同的列转向。
                for _ in range(2):
                    require(self.pos == (X, u), ('本圈开始时的空格位置不符', self.pos, X, u))
                    for d in marks:
                        require(self.pos[1] < d and u+14 <= d <= w-14, ('绕行列的位置不符合间距要求', u, d, w))
                        self.line(X, d)
                        self.line(Y, d)
                        self.line(Y, d+1)
                        self.line(X, d+1)
                    self.line(X, w)
                    self.line(Q, w)
                    self.line(Q, u+1)
                    self.line(X, u+1)
                    u, w = u+1, w-1

        if first:
            stage(B, C, 140*q, 4*q)
            self.line(A, u)
            self.line(A, 1)
            self.line(A-2, 1)
        else:
            stage(B, A, 132*q, 4*q)
            jump(D)
            stage(D, C, 140*q, 4*q)
            jump(C)
            stage(C, B, None, 8*q)
            jump(B)
            stage(B, C, 124*q, 4*q)
            jump(Q+1)
            require((u, w) == (9+48*q, self.n-1-48*q), ('走完水平带后左右边界的位置不符', u, w))
            self.line(Q+1, 3)
            self.line(A+6, 3)

    def decode(self):
        # 根据各水平带中 C 行的数字块编号恢复置换 π，并核对每组右格中的数字块。
        q = self.q
        decoded = []
        for k in range(q):
            B = 4+8*k
            p = [None]*q
            for j in range(q):
                v = self.index(B+1, 140*q+4*j)
                home = self.cells[v]
                i, rem = divmod(home-self.index(B, 144*q+1), 4)
                require(rem == 0 and 0 <= i < q and p[i] is None and self.cells[v+1] == home+1,
                        ('无法从中间局面恢复置换', k, j, home))
                p[i] = j
            decoded.append(tuple(p))
        return tuple(decoded)

    def check_slots(self):
        # 在最终局面中逐一核对四行各组的两个数字块及其位移，无需读取预设的置换。
        q = self.q
        for k in range(q):
            A = 3+8*k
            for src, col, dst, nxt in ((A, 132*q, A+2, 124*q),
                                       (A+1, 144*q+1, A+3, 136*q+1),
                                       (A+2, 140*q, A, 132*q),
                                       (A+3, 144*q+1, A+1, 120*q+1)):
                for i in range(q):
                    for e in (4*i, 4*i+1):
                        require(self.cells[self.index(dst, nxt+e)] == self.index(src, col+e),
                                ('最终局面中的数字块位置不符', k, src, e))

    def kick(self):
        # 从右下角出发，让空格按上、上、左、下、右、下的顺序绕行，经过上方的 2×2 区域。
        # 只有最后一步使曼哈顿距离之和减小。第一步移出的数字块在这一步回到原位。
        n = self.n
        tr, tl, bl, br = (n-2, n), (n-2, n-1), (n-1, n-1), (n-1, n)
        for cell in (br, tr, tl, bl, br):
            self.line(*cell)
        self.line(n, n, retract=True)
        for start, stop in ((tr, bl), (tl, tr), (bl, tl), (br, br)):
            require(self.cells[self.index(*stop)] == self.index(*start),
                    ('空格绕行六步后的数字块位置不符', start, stop))

    def play(self, ps, patch=False):
        q, n = self.q, self.n
        cut, total = lengths(n, q)
        if patch:
            self.kick()
            cut += 6
            total += 6
        zone = [self.index(r,c) for r in (n-2,n-1) for c in (n-1,n)]
        saved = [self.cells[x] for x in zone]
        self.line(n, 1)
        self.line(1+8*q, 1)
        for k in reversed(range(q)):
            self.band(k, ps[k], True)
        require(self.pos == (1, 1) and self.steps == cut, ('中间局面的空格位置或已走步数不符', self.pos, self.steps, cut))
        require(saved == [self.cells[x] for x in zone], '第一遍移动改变了保留区域内的排列')
        mid = self.decode()
        require(mid == ps, ('从中间局面恢复的置换与给定置换不符', mid, ps))
        self.line(1, 3)
        for k in range(q):
            self.band(k, ps[k], False)
        require(self.pos == (1+8*q, 3) and self.steps == total,
                ('终点的空格位置或总步数不符', self.pos, self.steps, total))
        self.check_slots()
        require(saved == [self.cells[x] for x in zone], '第二遍移动改变了保留区域内的排列')
        # 逐格比较各条路径的最终局面，再独立计算所有数字块的曼哈顿距离之和，空格不计。
        md = sum(abs(v//n - h//n) + abs(v%n - h%n)
                 for v, h in enumerate(self.cells) if v != h and h != self.blank)
        require(md + 2*patch == total, ('总步数与曼哈顿距离之和的差值不符', total, md))
        return mid


def unrank(q, rank):
    # 用阶乘进制依次恢复各水平带的置换，按编号枚举时无需预存所有排列。
    ps = []
    scale = factorial(q)
    for _ in range(q):
        rank, code = divmod(rank, scale)
        options = list(range(q))
        p = []
        for size in range(q, 0, -1):
            i, code = divmod(code, factorial(size-1))
            p.append(options.pop(i))
        ps.append(tuple(p))
    return tuple(ps)


def ranks(count, total, seed):
    if count == total:
        yield from range(total)
        return
    # 固定选取各带均为恒等置换的情况，其余组合采用无放回抽样。
    yield 0
    rng = Random(seed)
    seen = {0}
    while len(seen) < count:
        k = rng.randrange(total)
        if k not in seen:
            seen.add(k)
            yield k


def verify(q, n, count, seed=324739, patch=False):
    total = factorial(q)**q
    require(q >= 2 and n >= 256*q and 1 <= count <= total, ('水平带数、边长或路径条数超出范围', q, n, count))
    cut, length = lengths(n, q)
    if patch:
        cut += 6
        length += 6
        print('核对在右下角先绕行六步的构造。')
    mode = '穷举所有置换组合' if total == count else f'无放回抽样，随机种子为 {seed}'
    print(f'n={n}，q={q}。{mode}，逐步核对 {count} 条路径。')
    ref = None
    # 用中间局面恢复原来的排列编号，避免存储数量随 q 阶乘增长的全部中间局面。
    for t, k in enumerate(ranks(count, total, seed), 1):
        ps = unrank(q, k)
        board = Board(n, q)
        mid = board.play(ps, patch)
        rank, base = 0, factorial(q)
        for p in reversed(mid):
            opts = list(range(q))
            code = 0
            for j in p:
                code = code*len(opts)+opts.index(j)
                opts.remove(j)
            rank = rank*base + code
        require(rank == k, ('从中间局面恢复的排列编号不符', rank, k))
        if ref is None:
            ref = board.cells
        require(ref == board.cells, ('该路径的最终局面与第一条路径不同', t))
        if t <= 4:
            print(f'  中间局面 {t} 对应的置换为 {mid}，由各水平带的 C 行读出。')
    print(f'共得到 {count} 个不同的中间局面。每条路径走完第 {cut} 步时，空格均位于 (1, 1)。')
    print(f'逐格核对后确认，所有路径的最终局面相同，空格位于 ({1+8*q}, 3)。每条路径共 {length} 步，各数字块的曼哈顿距离之和为 {length-2*patch}。')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--q', type=int, default=2, help='水平带数，也表示每个水平带的置换阶数，最小为 2')
    p.add_argument('--n', type=int, help='数字华容道的边长，默认取最小值 256q')
    g = p.add_mutually_exclusive_group()
    g.add_argument('--all', action='store_true', help='检查全部 (q!)^q 条路径。q≥4 时耗时很长')
    g.add_argument('--samples', type=int, help='无放回抽样的路径条数，默认为 min(4,(q!)^q)')
    p.add_argument('--seed', type=int, default=324739, help='抽样使用的随机种子')
    p.add_argument('--kick', action='store_true', help='让空格先在右下角绕行六步再返回起点')
    args = p.parse_args()
    q, n = args.q, 256*args.q if args.n is None else args.n
    if q < 2 or n < 256*q:
        p.error('需满足 q ≥ 2 且 n ≥ 256q')
    total = factorial(q)**q
    count = total if args.all else 4 if args.samples is None else args.samples
    if not 1 <= count <= total:
        p.error('待检查的路径条数须在 1 与 (q!)^q 之间')
    verify(q, n, count, args.seed, args.kick)


if __name__ == '__main__':
    main()
