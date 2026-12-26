#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""核对数字华容道下部的两条环路、空格首次进入区域时的距离变化，以及每个候选入口对应的移动序列。"""
from __future__ import annotations
from collections import Counter
import argparse
import json
from pathlib import Path

Point = tuple[int, int]


def length(u: Point, v: Point) -> int:
    return abs(u[0]-v[0]) + abs(u[1]-v[1])


def polyline(points: list[Point]) -> list[Point]:
    result = [points[0]]
    for p in points[1:]:
        x, y = result[-1]
        dx, dy = p[0]-x, p[1]-y
        assert dx * dy == 0
        for _ in range(abs(dx) + abs(dy)):
            x += (dx > 0) - (dx < 0)
            y += (dy > 0) - (dy < 0)
            result.append((x, y))
    return result


def network(n: int, stop: int, rows: int, k: int) -> tuple[list[Point], list[Point], list[Point]]:
    assert rows >= 1 and k >= 1 and 4*k + 8 <= n and 8*rows <= n - stop
    road = [(n-1, 0)]
    for j in range(rows):
        y = 8*j
        road.extend([(n-1, y), (6, y), (6, y+1), (n-1, y+1)])
    road.extend([(n-1, 8*rows-1), (0, 8*rows-1), (0, n-stop)])
    primary = []
    secondary = []
    right = 4*k+4
    for j in range(rows-1, -1, -1):
        y = 8*j+1
        primary.append((6, y+4))
        for i in range(k-1, -1, -1):
            x = 4*i+8
            primary.extend([(x, y+4 if i == k-1 else y+3), (x, y+1),
                            (x-2, y+1), (x-2, y+3)])
        if j:
            primary.extend([(4, y+3), (4, y-4)])
        secondary.extend([(3, y+5), (right+2, y+5), (right+2, y+2), (3, y+2)])
    primary.extend([(2, 4), (2, 8*rows-3), primary[0]])
    secondary.extend([(1, 3), (1, 8*rows-2), secondary[0]])
    p = polyline(primary)[:-1]
    s = polyline(secondary)[:-1]
    r = polyline(road)
    assert len(p) == len(set(p)) and len(s) == len(set(s)) and len(r) == len(set(r))
    assert len(p) == (12*k + 16)*rows - 10
    assert len(s) == (8*k + 22)*rows - 6
    assert len(r)-1 == 2*(n-7)*rows + 2*n - 1 - stop
    assert not (set(r) & (set(p) | set(s)))
    assert all(0 <= x < n and 0 <= y <= n-stop for x, y in r+p+s)
    return p, s, r


def zone(x: int, y: int, rows: int, k: int) -> bool:
    return 1 <= x <= 4*k+6 and 2 <= y <= 8*rows-2 and (x <= 5 or 2 <= y % 8 <= 6)


def predicted(n: int, stop: int, rows: int, k: int):
    p, s, road = network(n, stop, rows, k)
    fp = {point: p[i-1] for i, point in enumerate(p)}
    fs = {point: s[i-1] for i, point in enumerate(s)}
    moved = {a: b for a, b in zip(road[1:], road)}
    touched = set(p) | set(s)
    for a in touched:
        b = fp.get(a, a)
        c = fs.get(b, b)
        assert length(a, c) == (a in fp) + (b in fs)
        moved[a] = c
    assert len(set(moved.values())) == len(moved)
    assert not any(zone(*v, rows, k) for v in road)
    assert all(zone(*v, rows, k) for v in touched)
    # 检查边界上的每个数字块。若向区域外移动一步，它到预定位置的曼哈顿距离应增加一。
    boundary = 0
    for x in range(1, 4*k+7):
        for y in range(2, 8*rows-1):
            if not zone(x, y, rows, k):
                continue
            dest = moved.get((x, y), (x, y))
            assert zone(*dest, rows, k)
            for u in [(x+1, y), (x-1, y), (x, y+1), (x, y-1)]:
                if not zone(*u, rows, k):
                    assert length(dest, u) == length(dest, (x, y)) + 1
                    boundary += 1
    return p, s, road, moved, boundary


def verify(n: int, stop: int, rows: int, k: int, full: bool, sample: dict | None = None) -> dict:
    p, s, road, moved, boundary = predicted(n, stop, rows, k)
    ps, ss, rs = set(p), set(s), set(road)
    total = sum(length(a, b) for a, b in moved.items())
    assert total == len(p) + len(s) + len(road) - 1
    assert total == (20*k + 2*n + 24)*rows + 2*n - 17 - stop
    gates = []
    for j in range(rows):
        for i in range(k):
            x, y = 8+4*i, 8*j+1
            g = (x+1, y+1)
            assert g not in ps and g not in ss and g not in rs and (x+1, y) in rs
            assert (x, y+2) in ps and (x, y+2) in ss
            gates.append(g)
    assert len(set(gates)) == len(gates)
    selected = range(len(gates)) if full else sorted({0, k-1, len(gates)//2, len(gates)-k, len(gates)-1})
    words = {}
    # 数字块按行从 1 开始编号。实际行号向下递增，局部坐标 y 向上递增。
    def number(v: Point) -> int:
        return (n-1-v[1])*n + v[0]+1
    for a in selected:
        g = gates[a]
        foot = g[0], g[1]-1
        cross = g[0]-1, g[1]+1
        i, j, b = p.index(cross), s.index(cross), road.index(foot)
        assert p[i+1] == (g[0]-1, g[1]) and s[j-1] == (g[0], g[1]+1)
        route = road[:b+1] + [g] + p[i+1:] + p[:i+1] + s[j+1:] + s[:j] + [g] + road[b:]
        at, paid = {}, Counter()
        for cur, nex in zip(route, route[1:]):
            assert length(cur, nex) == 1
            block = at.pop(nex, nex)
            assert block != (n-1, 0) and cur not in at
            at[cur] = block
            paid[block] += 1
        assert {src: dest for dest, src in at.items() if dest != src} == moved
        assert paid[g] == 2 and len(route)-1 == total+2
        assert all(paid[src] == length(src, dest) for src, dest in moved.items())
        assert all(paid[src] == 0 for src in gates if src != g)
        assert route[-1] == (0, n-stop) and all(v[1] < n-stop for v in route[:-1])
        if sample is not None:
            # 对小规模实例记录空格的移动方向，从初始排列重新执行每一步，逐格比较所得的最终局面。
            compass = {(1,0): "R", (-1,0): "L", (0,1): "U", (0,-1): "D"}
            word = "".join(compass[b[0]-a[0], b[1]-a[1]] for a,b in zip(route, route[1:]))
            words[number(g)] = word
            array = list(range(1, n*n)) + [0]
            pos = n*n-1
            fees = Counter()
            for direction in word:
                dest = pos + dict(U=-n, D=n, L=-1, R=1)[direction]
                assert 0 <= dest < n*n and length(divmod(pos,n), divmod(dest,n)) == 1
                fees[array[dest]] += 1
                array[pos], array[dest] = array[dest], array[pos]
                pos = dest
            assert pos == (stop-1)*n
            for d, tile in enumerate(array):
                if tile:
                    assert fees[tile] == length(divmod(d,n),divmod(tile-1,n)) + 2*(tile == number(g))
            board = [array[i:i+n] for i in range(0,n*n,n)]
            assert board == sample.setdefault("final", board)
    if sample is not None:
        sample.update(n=n, stop=stop, manhattan=total, steps=total+2, blank_words=words)
    return dict(n=n, stop=stop, rows=rows, per_row=k, ports=len(gates), tested=len(selected),
                primary=len(p), secondary=len(s), road=len(road)-1, manhattan=total,
                steps=total+2, boundary=boundary)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="将本次计算结果保存为 JSON 文件")
    parser.add_argument("--check", type=Path, help="将本次计算结果与指定的 JSON 文件逐项对照")
    parser.add_argument("--sample", type=Path, help="另存论文中 17 阶示例的最终局面和四条空格移动序列")
    args = parser.parse_args()
    example = {}
    inputs = [12, 16, 17, 20, 24, 31, 32, 47, 48, 63, 64, 512, 513, 768]
    data = []
    for n in inputs:
        stop = 1+8*(n//256)
        k, rows = (n-8)//4, (n-stop)//8
        item = verify(n, stop, rows, k, n <= 64, example if n==17 else None)
        data.append(item)
        print(n, item, flush=True)
    if args.check:
        assert data == json.loads(args.check.read_text(encoding="utf-8"))
    if args.report:
        args.report.write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")
    if args.sample:
        args.sample.write_text(json.dumps(example, indent=2)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
