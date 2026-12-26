#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""在只记录一个数字块和空格位置的投影图上执行零一广度优先搜索，检验利用跨界信息后能否准确计入额外的两步。"""
from __future__ import annotations
from collections import deque
import argparse
import json
from pathlib import Path

from payer_area import network, zone
from payer_replay import Board, cell, charges, walk


def position(n: int, q: int, k: int, t: int):
    # 先沿下部路径逐步移动。若上部有水平带，则在每带选取恒等置换，走完两遍后核对各组数字块的位置。
    e = 8*q + 1
    red, blue, road = network(n, e, t, k)
    i = red.index((8, 3))
    j = blue.index((8, 3))
    pause = road.index((9, 1))
    gate = [(9, 2)]
    route = (road[:pause+1] + gate + red[i+1:] + red[:i+1] + blue[j+1:] + blue[:j]
             + gate + road[pause:])
    lower = walk(n, route)[0]
    if q == 0:
        return lower, len(route)-1
    b = Board(n, q)
    b.cells = lower
    b.pos = e, 1
    plain = list(range(q))
    for z in reversed(range(q)):
        b.band(z, plain, True)
    b.line(1, 3)
    for z in range(q):
        b.band(z, plain, False)
    b.check_slots()
    return b.cells, len(route)-1+b.steps


def database(n: int, edges, goal: int, special: bool):
    # 正向和反向的移动费用相同。从目标局面反向遍历整个投影图，不用曼哈顿距离剪枝。
    size = n*n
    first = goal*size+size-1
    dist = [-1] * (size*size)
    seen = bytearray(size*size)
    dist[first] = 0
    queue = deque([first])
    while queue:
        idx = queue.popleft()
        if seen[idx]:
            continue
        seen[idx] = 1
        target, blank = divmod(idx, size)
        for other, crossing in edges[blank]:
            moved = other == target
            fee = special if crossing else moved
            new = (blank if moved else target)*size + other
            price = dist[idx]+fee
            if dist[new] < 0 or price < dist[new]:
                dist[new] = price
                (queue.append if fee else queue.appendleft)(new)
    assert sum(seen) == size*(size-1)
    return dist


def run(n: int):
    q, k = n//256, (n-8)//4
    e = 1+8*q
    t = (n-e)//8
    board, cost = position(n, q, k, t)
    inv = [0]*(n*n)
    for pos, label in enumerate(board):
        inv[label] = pos
    price = charges(n, board)
    md = sum(map(sum, price))
    assert md+2 == cost
    tag = cell(n, (8, 2))
    assert inv[tag] == cell(n, (9, 3))
    color = [zone(x%n, n-1-x//n, t, k) for x in range(n*n)]

    def fold(u):
        a, b = divmod(u, n)
        a += 1
        b += 1
        if a <= e:
            return a, b
        if b <= 1:
            return e, b+1
        if b <= 6:
            return e, b
        if b <= 4*k+7 or a <= e+1:
            return e, b-1
        return e, b-2

    small = n <= 17
    edges = [] if small else None
    cut = 0
    for x in range(n*n):
        r, c = divmod(x, n)
        adjacent = [y for y in (x+1, x-1, x+n, x-n)
                    if 0 <= y < n*n and abs(y%n-c)+abs(y//n-r) == 1]
        if small:
            edges.append([(y, color[x] != color[y]) for y in adjacent])
        a, b = fold(x)
        for y in adjacent:
            crosses = color[x] != color[y]
            cut += crosses and x < y
            i, j = fold(y)
            assert abs(i-a)+abs(j-b) <= 1-crosses
        if x != n*n-1:
            assert color[x] == color[inv[x]]
        if color[x] and price[0][board[x]]+price[1][board[x]] == 2:
            assert all(color[w] for w in adjacent)

    result = dict(n=n, e=e, md=md, length=cost, distinguished_tile=tag+1,
                  directed_arcs_checked=4*n*(n-1), crossing_edges=cut)
    if small:
        lookup = []
        blank = inv[n*n-1]
        for i in range(n*n-1):
            dist = database(n, edges, i, i == tag)
            value = dist[inv[i]*(n*n)+blank]
            assert value == price[0][i]+price[1][i]+2*(i == tag)
            lookup.append(value)
        assert sum(lookup) == cost
        result.update(tables=len(lookup), entries=n*n*(n*n-1)**2, total=sum(lookup),
                      special_cost=lookup[tag])
    print(result, flush=True)
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--report", type=Path, help="将本次计算结果保存为 JSON 文件")
    ap.add_argument("--check", type=Path, help="将本次计算结果与指定的 JSON 文件逐项对照")
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("请启用 Python 的默认断言检查，运行时不要使用 -O 或 -OO 选项。")
    data = [run(n) for n in (12, 16, 17, 512, 513, 768)]
    if args.report:
        args.report.write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")
    if args.check:
        assert json.loads(args.check.read_text(encoding="utf-8")) == data


if __name__ == "__main__":
    main()
