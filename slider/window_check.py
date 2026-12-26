# SPDX-License-Identifier: MIT
"""独立检查数字华容道篇第四至六节的局部坐标，不读任何生成器输出。

用法是 python window_check.py。只用标准库。四个方向均为共边一步，空格也占一个格。
"""
from __future__ import annotations

import itertools
import json
from collections import defaultdict
from typing import Iterable

Cell = tuple[int, int]
Strip = tuple[Cell, ...]
LEFT: Strip = ((-6, -2), (-4, -2), (-2, -2), (-2, 0), (-4, 0), (-6, 0))
RIGHT: Strip = (
    (2, 0), (4, 0), (6, -1), (8, -1), (10, -2), (12, -2),
    (12, 0), (10, 0), (8, 1), (6, 1), (4, 2), (2, 2),
)
HALVES = (LEFT, RIGHT)
LEAVES = ((-1, 2), (1, -2))
STAR = ((1, 2), (0, -1))
CORE = (0, 0)
BLOCKS = LEFT + RIGHT + LEAVES + (CORE,)
END = ((-6, -1), (13, 0))
ENTRY = ((-1, 0), (2, 1))
DOOR = ((0, 0), (1, 1))
OUTER = ((-7, -1), (14, 0))


def check(ok: bool, msg: str) -> None:
    if not ok:
        raise AssertionError(msg)


def adjacent(a: Cell, b: Cell) -> bool:
    return abs(a[0] - b[0]) + abs(a[1] - b[1]) == 1


def square(p: Cell) -> Strip:
    x, y = p
    return ((x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1))


def rectangle(x: int, y: int, w: int, h: int) -> set[Cell]:
    return {(x + i, y + j) for i in range(w) for j in range(h)}


def union(blocks: Iterable[Cell]) -> set[Cell]:
    return {q for p in blocks for q in square(p)}


def neighbors(x: Cell) -> set[Cell]:
    a, b = x
    return {(a + i, b + j) for i, j in ((1, 0), (-1, 0), (0, 1), (0, -1))}


def check_shape() -> dict:
    expected = (
        rectangle(-6, -2, 6, 4) | rectangle(-1, 2, 2, 2),
        rectangle(2, 0, 4, 4) | rectangle(6, -1, 4, 4) |
        rectangle(10, -2, 4, 4) | rectangle(1, -2, 2, 2),
    )
    occupied = union(BLOCKS)
    check(len(occupied) == 4 * len(BLOCKS), "开关内部重叠")
    check(set(STAR + OUTER).isdisjoint(occupied), "经过的外格被覆盖")
    for i in range(2):
        part = union(HALVES[i] + (LEAVES[i],))
        check(part == expected[i], "半管轮廓有误")
        edge = set().union(*(neighbors(x) for x in part))
        check(not edge.intersection(expected[1 - i]), "两半直接相邻")
        check(DOOR[1 - i] not in edge and DOOR[i] in edge, "能从近半管直接摸到错向门")
        check(STAR[i] in edge and adjacent(STAR[i], DOOR[1 - i]), "付费外格不能接入错向门")
    a, b, c, d = square(CORE)
    targets = {(a, c, d, b), (d, a, c, b)}
    candidates = [sorted({t[j] for t in targets}) for j in range(4)]
    theoretical = {t for t in itertools.product(*candidates) if len(set(t)) == 4}
    check(theoretical == targets, "候选表存在非预期补全")
    # 负对照。左叶多伸一格时出现一条直接进入错误门的实格边，割条件应当失效。
    distorted = expected[0] | {(1, 2)}
    check(any(adjacent(p, DOOR[1]) for p in distorted), "负对照未能命中开门错误")
    return {"微块数": len(BLOCKS), "实格数": len(occupied), "候选补全": len(theoretical)}


def gate_options() -> tuple[list[Cell], list[list[tuple[Cell, Cell]]]]:
    blocks: list[Cell] = []
    options: list[list[tuple[Cell, Cell]]] = []
    forced = set(ENTRY + END)
    for strip in HALVES:
        for i, current in enumerate(strip):
            prev = strip[i - 1]
            matches = [(a, b) for a in square(prev) for b in square(current) if adjacent(a, b)]
            special = forced.intersection(square(current))
            if special:
                matches = [(a, b) for a, b in matches if b in special]
            check(bool(matches), "相位错一行后无可选门")
            blocks.append(current)
            options.append(matches)
    return blocks, options


def ordered_ring(p: Cell, gate: Cell, reverse: bool) -> Strip:
    s = square(p)
    k = s.index(gate)
    step = -1 if reverse else 1
    return tuple(s[(k + j * step) % 4] for j in range(4))


def replay(links: dict[Cell, tuple[Cell, Cell]], near: int, chosen: int) -> int:
    """从近侧外格出发再回来。每个临时移开的数字块都按数字华容道的移动规则复位。"""
    out = OUTER[near]
    edges: dict[Cell, list[Cell]] = defaultdict(list)
    boxes: dict[Cell, Strip] = {}
    expected: dict[Cell, Cell] = {}
    for s, strip in enumerate(HALVES):
        opening = END[s] if near == s else ENTRY[s]
        for p in strip:
            parent, gate = links[p]
            if gate != opening:
                edges[parent].append(gate)
            boxes[gate] = ordered_ring(p, gate, False)
    for p, gate, source in zip(LEAVES, ((-1, 2), (2, -1)), ((-1, 1), (2, 0))):
        boxes[gate] = ordered_ring(p, gate, False)
        edges[source].append(gate)
    edges[out].append(END[near])
    edges[DOOR[1 - near]].append(ENTRY[1 - near])
    gate = DOOR[chosen]
    boxes[gate] = ordered_ring(CORE, gate, bool(chosen))
    if near == chosen:
        edges[ENTRY[near]].append(gate)
    else:
        edges[((0, 2), (1, -1))[near]].append(STAR[near])
        edges[STAR[near]].append(gate)
    for anchor, u, v, w in boxes.values():
        expected.update({anchor: anchor, u: v, v: w, w: u})

    board = {q: q for q in expected}
    board[out] = out
    if near != chosen:
        board[STAR[near]] = STAR[near]
    blank = out
    seen: set[Cell] = set()
    count = 0

    def step(dest: Cell) -> None:
        nonlocal blank, count
        check(adjacent(blank, dest) and dest in board, "出现非共边步")
        board[blank], board[dest] = board[dest], board[blank]
        blank = dest
        count += 1

    def dfs(here: Cell) -> None:
        check(blank == here and here not in seen, "递归入口冲突")
        seen.add(here)
        s = boxes.get(here, (here,))
        for x in s:
            if x != here:
                step(x)
            for y in edges[x]:
                step(y)
                dfs(y)
                step(x)
        if len(s) > 1:
            step(here)

    dfs(out)
    a, b, c, d = square(CORE)
    check(tuple(board[q] for q in (a, b, c, d)) == ((a, c, d, b), (d, a, c, b))[chosen],
          "桥块的局部最终排列有误")
    check(all(board[q] == expected.get(q, q) for q in board), "临时移开的数字块没有复位")
    check(blank == out and count == 6 * len(BLOCKS) + 2 * (near != chosen), "外格总费用有误")
    return count


def bridge() -> dict:
    result = check_shape()
    blocks, choices = gate_options()
    total = 0
    for option in itertools.product(*choices):
        links = dict(zip(blocks, option))
        lengths = [replay(links, i, j) for i in range(2) for j in range(2)]
        total += 1
    return result | {"可选门布置": total, "逐步回放数": 4 * total, "四方向费用": lengths}


def cap_visit(remote: bool, reverse_u: bool, reverse_body: bool) -> int:
    """按《所有真子路最优》的两个方向回放端头。外接入口本身不在此计费。"""
    gate = {"U": (0, 0), "N": (2, 1), "a": (4, 0), "b": (-1, 3), "c": (3, 3),
            "d": (5, 2), "f": (-1, 4), "g": (1, 4), "h": (2, 4)}
    top = {"U": (0, 0), "N": (2, 0), "a": (4, 0), "b": (-2, 2), "c": (2, 2),
           "d": (4, 2), "f": (-2, 4), "g": (0, 4), "h": (2, 4)}
    rings = {gate[k]: ordered_ring(top[k], p, reverse_u if k == "U" else reverse_body)
             for k, p in gate.items()}
    out = (6, 2) if remote else (-1, 0)
    branches = [((3, 0), "a"), ((4, 3), "c"), ((2, 3), "h"), ((2, 4), "g"),
                ((0, 4), "f"), ((-1, 4), "b")]
    if remote:
        branches += [(out, "d"), ((2, 2), "N"), ((-1, 0), "U")]
    else:
        branches += [(out, "U"), ((1, 1), "N"), ((5, 1), "d")]
    kids: dict[Cell, list[Cell]] = defaultdict(list)
    for src, name in branches:
        kids[src].append(gate[name])
    if remote:
        kids[(-1, 2)].append((-1, 1))
        kids[(-1, 1)].append((-1, 0))

    def record(p: Cell) -> list[Cell]:
        walk = []
        ring = rings.get(p, (p,))
        for cell in ring:
            if p != cell:
                walk.append(cell)
            for q in kids[cell]:
                walk += [q] + record(q) + [cell]
        return walk + ([p] if p in rings else [])

    goal: dict[Cell, Cell] = {out: out}
    if remote:
        goal.update({q: q for q in ((-1, 0), (-1, 1))})
    for a, b, c, d in rings.values():
        check({a, b, c, d}.isdisjoint(goal), "端头错位")
        goal.update({a: a, b: c, c: d, d: b})
    board = {p: p for p in goal}
    path, blank = record(out), out
    for step in path:
        check(adjacent(step, blank), "端头存在非共边步")
        board[blank], board[step] = board[step], board[blank]
        blank = step
    check(goal == board and blank == out, "端头终局错误")
    check(len(path) == 54 + 4 * remote, "端头总费错误")
    return len(path)


def sealed_cap(reverse_u: bool, reverse_n: bool) -> tuple[int, int]:
    """不用星格，只用 N 的四步内环。构造 U 付十二、N 付六的取等见证。"""
    outside = (2, 2)
    u_ring = ordered_ring((0, 0), (0, 0), reverse_u)
    n_ring = ordered_ring((2, 0), (2, 1), reverse_n)
    upper, lower = (1, 0), (1, 1)
    entries = (lower, upper) if reverse_u else (upper, lower)
    path = []
    stage = 0
    for q in n_ring + (n_ring[0],):
        path.append(q)
        if stage < 2 and adjacent(q, entries[stage]):
            p = entries[stage]
            loop = ordered_ring((0, 0), p, bool(stage))
            path.extend(loop + (p, q))
            stage += 1
    path.append(outside)
    goal = {outside: outside}
    for a, b, c, d in (u_ring, n_ring):
        goal.update({a: a, b: c, c: d, d: b})
    board = {p: p for p in goal}
    blank = outside
    uc = nc = 0
    for q in path:
        check(adjacent(blank, q), "封闭访问出现非共边步")
        uc += board[q] in u_ring
        nc += board[q] in n_ring
        board[blank], board[q] = board[q], board[blank]
        blank = q
    check(board == goal and (uc, nc) == (12, 6), "封闭端头未能达到精确下界")
    return uc, nc


def cap() -> dict:
    for u, n in itertools.product((False, True), repeat=2):
        opened = [cap_visit(remote, u, n) for remote in (False, True)]
        closed = sealed_cap(u, n)
    return {"两方向含九块": opened, "不用星格时仅计U与N": closed, "内环绕向组合": 4}


def straight_door() -> dict:
    """矩形环在门处直行的负对照。外部数字全部复位，错门首入只付面积加二。"""
    route = "DDDRRUULLURRDLURRDDLURDRUULDLLURRRDDLULULLDRRRULDLLU"
    displacement = {"D": (0, 1), "U": (0, -1), "L": (-1, 0), "R": (1, 0)}
    ring = ((2, 2), (2, 3), (1, 3), (0, 3), (0, 2))
    gate = (1, 2)
    group = set(ring) | {gate}
    board = {(x, y): (x, y) for x in range(5) for y in range(5)}
    target = board.copy()
    for source, destination in zip(ring, ring[1:] + ring[:1]):
        target[destination] = source
    blank = (0, 0)
    fees: list[int] = []
    first = None
    for i, letter in enumerate(route, start=1):
        dx, dy = displacement[letter]
        cell = (blank[0] + dx, blank[1] + dy)
        check(cell in board, "直边门反例出界")
        if cell in group and first is None:
            first = cell
        if board[cell] in group:
            fees.append(i)
        board[blank], board[cell] = board[cell], board[blank]
        blank = cell
    check(board == target, "直边门反例的终局错误")
    check(first == (0, 2) and len(fees) == len(group) + 2, "反例未付精确费用")
    return {"总长度": len(route), "首次进入": first, "门": gate, "本组付费步": fees}


def junction() -> dict:
    """四端面任取接触格。先枚举生成树下界，再独立搭建全部四臂接法。"""
    spans = routes = 0
    for depth in (2, 3, 4, 7):
        for w in (-1, 0, 1, 2, 3):
            # 按西、东、北、南四臂编号。w 为 -1 表示没有退一格的臂。
            lo, hi = 3 - 4 * depth, 4 * depth
            ends = (
                [(lo - (w == 0), j) for j in range(4)],
                [(hi + (w == 1), j) for j in range(4)],
                [(i, lo - (w == 2)) for i in range(4)],
                [(i, hi + (w == 3)) for i in range(4)],
            )
            for r in (2, 3, 4):
                for arms in itertools.combinations(range(4), r):
                    minimum = 10**6
                    for contact in itertools.product(*(ends[a] for a in arms)):
                        xs, ys = zip(*contact)
                        minimum = min(minimum, max(xs) - min(xs) + max(ys) - min(ys) - r + 1)
                        spans += 1
                    target = {2: 8 * depth - 7, 3: 12 * depth - 8, 4: 16 * depth - 9}[r]
                    if arms in ((0, 1), (2, 3)):
                        target += 3
                    check(minimum == target + (w in arms), "交口跨度最小值错误")
            for parent in range(4):
                # 把父管和正对方放到水平方向。两侧子管的门可取不同横坐标。
                faces = ends if parent < 2 else tuple(
                    [(y, x) for x, y in ends[i]] for i in (2, 3, 0, 1))
                for a, b, c in itertools.product((1, 2), repeat=3):
                    west, east, north, south = (
                        faces[0][a], faces[1][a], faces[2][b], faces[3][c])
                    cells = ({(x, a) for x in range(west[0] + 1, east[0])}
                             | {(b, y) for y in range(north[1] + 1, a)}
                             | {(c, y) for y in range(a + 1, south[1])})
                    check(len(cells) == 16 * depth - 9 + (w != -1), "四臂配线付费有误")
                    network = cells | {west, east, north, south}
                    seen = {west}
                    stack = [west]
                    links = 0
                    while stack:
                        x = stack.pop()
                        for y in neighbors(x).intersection(network):
                            links += 1
                            if y not in seen:
                                seen.add(y)
                                stack.append(y)
                    check(seen == network, "配线未连通")
                    check(links == 2 * (len(network) - 1), "配线存在圈")
                    routes += 1
    return {"跨度样本": spans, "四方交错接法": routes}


if __name__ == "__main__":
    result = {"斜角桥": bridge(), "交口": junction(), "端头": cap(), "直边门反例": straight_door()}
    print(json.dumps(result, ensure_ascii=False, indent=2))
