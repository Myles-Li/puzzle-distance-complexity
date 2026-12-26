#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""逐步核对数字华容道的移动序列、九格窗口、同行或同列交换，以及四种读取顺序下的逆序数。无需建立模式数据库。"""
from __future__ import annotations
import argparse
import itertools
import json
import sys
from array import array
from pathlib import Path
from payer_area import network

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "check"))
from geodesics import Board  # noqa: E402


def cell(n: int, xy: tuple[int, int]) -> int:
    # 将论文中的局部坐标换成按行从零开始的格子编号。每个数字块用目标位置的编号表示。
    x, y = xy
    assert 0 <= x < n and 0 <= y < n
    return (n-y-1)*n+x


def walk(n, route, free=(), pause=None):
    blank = n*n-1
    board = array('I', range(n*n))
    cost = [array('I', [0]) * (n*n), array('I', [0]) * (n*n)]
    assert route[0] == (n-1, 0)
    hold = None
    prev = blank
    for idx, xy in enumerate(route[1:], 1):
        nxt = cell(n, xy)
        i, j = divmod(prev, n)
        r, c = divmod(nxt, n)
        tile = board[nxt]
        assert board[prev] == blank and tile != blank
        if idx in free:
            assert (i == r or j == c) and tile == free[idx]
        else:
            assert abs(i-r) + abs(j-c) == 1
            cost[i != r][tile] += 1
        board[prev], board[nxt] = tile, blank
        prev = nxt
        if idx == pause:
            hold = board[:]
    return board, cost, hold


def charges(n, board):
    bill = [array('I', [0]) * (n*n), array('I', [0]) * (n*n)]
    for i, a in enumerate(board):
        if a != n*n-1:
            bill[0][a] = abs(i%n-a%n)
            bill[1][a] = abs(i//n-a//n)
    return bill


def inversions(n, board, vertical, rev):
    # 依次按行或按列读取数字块的编号。每行或每列按指定方向读取，用树状数组计算相对于目标局面的逆序数。
    count = 0
    tree = [0]*(n*n+1)
    subs = range(n-1, -1, -1) if rev else range(n)
    for a in range(n):
        for b in subs:
            label = board[a*n+b if vertical else b*n+a]
            if label == n*n-1:
                continue
            r, c = divmod(label, n)
            major, minor = (r, c) if vertical else (c, r)
            key = major*n+(n-1-minor if rev else minor)
            # 按相反顺序给树状数组编号。已读数字块在目标序列中的位置越靠后，对应的索引越小。
            j = n*n-key
            i = j-1
            while i:
                count += tree[i]
                i -= i & -i
            while j <= n*n:
                tree[j] += 1
                j += j & -j
    return count


def lower(n, e, t, k):
    p, q, road = network(n, e, t, k)
    m = k//3
    cases = list(itertools.product(range(t), range(k))) if n <= 32 else [
        (0, 0), (0, m), (t-1, 1), (t-1, k-1)]
    baseline = None
    windows = jumps = 0
    for band, tooth in cases:
        a, b = 8+4*tooth, 8*band
        foot, gate, cross = (a+1, b+1), (a+1, b+2), (a, b+3)
        f = cell(n, gate)
        ip, iq = p.index(cross), q.index(cross)
        red = p[ip+1:] + p[:ip+1]
        blue = q[iq+1:] + q[:iq]
        assert red[0] == (a, b+2) and red[-1] == cross and blue[-1] == (a+1, b+3)

        def make(anchor, arc):
            return road[:anchor+1] + [gate] + arc + blue + [gate] + road[anchor:]

        pos = road.index(foot)
        route = make(pos, red)
        pause = pos+2+red.index((6, 4))
        final, paid, hold = walk(n, route, pause=pause)
        if baseline is None:
            baseline = final
            md = charges(n, final)
        assert baseline == final and final[cell(n, (0, n-e))] == n*n-1
        assert paid[1][f] == 2 and final[f] == f
        paid[1][f] -= 2
        assert paid == md

        # 分别检验同行和同列交换。每次检验中的两次零费用交换必须涉及同一个数字块和同一对格子，其余数字块的移动次数逐个核对。
        for v in (pos, next(i for i, xy in enumerate(road) if xy[1] == b+2)):
            route = make(v, red)
            drop = len(route)-len(road)+v
            board, paid, _ = walk(n, route, {v+1: f, drop: f})
            assert board == baseline and paid == md
            jumps += 1

        if tooth+1 < k:
            assert red[-5:] == [(a+2,b+3), (a+2,b+4), (a+1,b+4), (a,b+4), (a,b+3)]
            route = make(pos, red[:-4]+[(a+1,b+3), cross])
            board, paid, _ = walk(n, route)
            hidden = {cell(n, (i, j)) for i in range(a, a+3) for j in range(b+2, b+5)}
            # 跟踪目标位置在窗口外的所有数字块。先对照它们的位置和移动次数，再按轴核对未跟踪数字块的移动总次数。
            assert all(x == y or (x in hidden and y in hidden) for x, y in zip(board, baseline))
            for actual, target in zip(paid, md):
                assert all(x == y or i in hidden for i, (x, y) in enumerate(zip(actual, target)))
                assert sum(actual) == sum(target)
            windows += 1

        if band == 0 and tooth == m and k >= 3:
            for col, height in [(6, 2), (8, 4)]:
                for i in itertools.chain(range(m), range(m+1, 2*m+1)):
                    original = cell(n, (4*i+col, 3))
                    after = cell(n, (4*i+col, height))
                    assert hold[after if i < m else original] == original
                    assert final[after] == original
    result = dict(n=n, e=e, t=t, k=k, tested_walks=len(cases), tested_windows=windows,
                  tested_exchanges=jumps, manhattan=sum(map(sum, md)), extra=2)
    if n >= 512:
        assert 35*t*(k-1) >= n*n and m*m >= n-1
        result.update(ports=t*k, windows=t*(k-1), reversal_pairs=m*m)
    return baseline, result


def upper(n, q, base, initial):
    mids = []
    end = None
    data = []
    perms = list(itertools.permutations(range(q)))
    for ps in itertools.product(perms, repeat=q):
        b = Board(n, q)
        b.cells = base[:]
        b.pos = 1+8*q, 1
        for i in reversed(range(q)):
            b.band(i, ps[i], True)
        assert b.pos == (1, 1) and b.decode() == ps and b.cells not in mids
        mids.append(b.cells[:])
        md = list(map(sum, charges(n, b.cells)))
        assert sum(md) == initial + b.steps
        inv = [[inversions(n, b.cells, d, rev) for rev in (False, True)] for d in (False, True)]
        assert all(max(inv[d]) <= (n-1)*md[d] for d in (0, 1))
        data.append(dict(order=[list(p) for p in ps], horizontal=md[0], vertical=md[1],
                         inversions_H=inv[0], inversions_V=inv[1], intermediate_md=sum(md)))
        b.line(1, 3)
        for i in range(q):
            b.band(i, ps[i], False)
        b.check_slots()
        assert b.pos == (1+8*q, 3)
        if end is None:
            end = b.cells[:]
        assert end == b.cells
        assert sum(map(sum, charges(n, b.cells))) == initial+b.steps
    return dict(intermediate_states=data, start_md=initial+b.steps, distance=initial+b.steps+2)


def run():
    out = []
    for n in (17, 32, 512):
        q = n//256
        e = 1+8*q
        base, result = lower(n, e, (n-e)//8, (n-8)//4)
        if q:
            result.update(upper(n, q, base, result["manhattan"]))
        out.append(result)
        print(result, flush=True)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="将本次计算结果保存为 JSON 文件")
    parser.add_argument("--check", type=Path, help="将本次计算结果与指定的 JSON 文件逐项对照")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("请启用 Python 的默认断言检查，运行时不要使用 -O 或 -OO 选项。")
    data = run()
    if args.report:
        args.report.write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")
    if args.check:
        assert json.loads(args.check.read_text(encoding="utf-8")) == data


if __name__ == "__main__":
    main()
