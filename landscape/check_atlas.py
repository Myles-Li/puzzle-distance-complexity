# SPDX-License-Identifier: MIT
"""独立核验三个数字块循环错位时的最短路区间。五阶只需从两端各搜八步。"""

from __future__ import annotations

from collections import Counter, deque
from math import comb
from typing import Iterator


def steps(x: bytes, n: int) -> Iterator[tuple[str, bytes]]:
    # 本程序直接从按格编号的字节数组生成一步可达的所有局面。
    z = x.index(0)
    r, c = divmod(z, n)
    for cmd, dr, dc in (("U", -1, 0), ("L", 0, -1), ("D", 1, 0), ("R", 0, 1)):
        if 0 <= r + dr < n and 0 <= c + dc < n:
            p = z + dr*n + dc
            y = bytearray(x)
            y[z], y[p] = y[p], 0
            yield cmd, bytes(y)


def sphere(start: bytes, n: int, bound: int) -> dict[bytes, int]:
    distance = {start: 0}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        d = distance[x]
        if d < bound:
            for _, y in steps(x, n):
                if y not in distance:
                    distance[y] = d+1
                    queue.append(y)
    return distance


def inward(x: bytes, n: int, ds: dict[bytes, int]) -> Iterator[str]:
    # 回溯所有距离逐步减一的分支，记录空格动作。
    if ds[x] == 0:
        yield ""
        return
    for move, y in steps(x, n):
        if ds.get(y) == ds[x]-1:
            for rest in inward(y, n, ds):
                yield move + rest


def backwards(path: str) -> str:
    return path[::-1].translate(str.maketrans("UDLR", "DURL"))


def count_expansions(start: bytes, goal: bytes, n: int, ranks: dict[bytes, int],
                     switch: int, guarded: bool) -> int:
    # 仅在最短路区间上处理同键决策。精确估价下其他候选的键严格更高。
    # 同层候选使用字典插入次序，弹出目标本身不计作展开。
    waiting = {start: None}
    expanded: set[bytes] = set()
    while waiting:
        if guarded and goal in waiting:
            return len(expanded)
        sign = 1 if len(expanded) < switch else -1
        x = min(waiting, key=lambda x: sign*ranks[x])
        if x == goal:
            return len(expanded)
        del waiting[x]
        assert x not in expanded
        expanded.add(x)
        for _, y in steps(x, n):
            if ranks.get(y) == ranks[x]+1 and y not in expanded:
                waiting.setdefault(y, None)
    raise AssertionError("最短路区间未连到目标")


def replay(n: int) -> None:
    goal = bytes((*range(1, n*n), 0))
    board = bytearray(goal)
    board[0], board[1], board[n] = 2, n+1, 1
    start = bytes(board)
    # 两个半径相同的球初次相交时，所有最短解的中点必在交集中。
    half = 2*n-2
    left, right = sphere(start, n, half), sphere(goal, n, half)
    meet = set(left) & set(right)
    assert meet
    optimum = min(left[x]+right[x] for x in meet)
    assert optimum == 2*half
    paths = {backwards(a)+b for x in meet if left[x]+right[x] == optimum
             for a in inward(x, n, left) for b in inward(x, n, right)}
    ranks: dict[bytes, int] = {}
    d = half-2
    for path in sorted(paths):
        a = path[:d]
        assert set(a) <= {"U", "L"} and a.count("U") == a.count("L") == n-2
        assert path == a + "ULDR" + backwards(a)
        x = start
        for i, step in enumerate(path):
            assert ranks.setdefault(x, i) == i
            x = dict(steps(x, n))[step]
        assert x == goal
        assert ranks.setdefault(x, optimum) == optimum
    widths = Counter(ranks.values())
    peaks = comb(2*n-4, n-2)
    expected = 2*comb(2*n-2, n-1)-2+3*peaks
    assert len(paths) == peaks == widths[d] and len(ranks) == expected
    if n >= 5:
        assert widths[optimum-3] == 8
    print(f"n={n}，两端半径 {half}，球大小 {len(left)} 与 {len(right)}，最短解长 {optimum}")
    print(f"最短路径 {len(paths)} 条，峰顶 {widths[d]} 个，最短路区间 包含 {len(ranks)} 个局面（含两端）")
    print("按起点距离分层", [widths[i] for i in range(optimum+1)])
    for guarded in (False, True):
        observed = {count_expansions(start, goal, n, ranks, k, guarded)
                    for k in range(expected)}
        last = expected - (2 if guarded else 1)
        assert observed == set(range(optimum, last+1))
        print(("目标同键优先" if guarded else "常规出队") +
              f"的展开数恰覆盖 {optimum} 到 {last}，共 {len(observed)} 个整数。")


if __name__ == "__main__":
    for size in (3, 4, 5):
        replay(size)
