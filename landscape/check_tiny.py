# SPDX-License-Identifier: MIT
"""独立复核一道三个数字块循环错位的 24p。数组逐格记录编号，不调用几何构造或 Lean。"""
from __future__ import annotations

from collections import deque
from heapq import heappush, heappop
from itertools import count

N = 5
GOAL = bytes((*range(1, N * N), 0))
X = bytes((2, 6, 3, 4, 5,
           1, 7, 8, 9, 10,
           11, 12, 13, 14, 15,
           16, 17, 18, 19, 20,
           21, 22, 23, 24, 0))
# 字母表示空格方向，生成次序为上、左、下、右。
MOVES = (("U", -1, 0), ("L", 0, -1), ("D", 1, 0), ("R", 0, 1))


def score(x: bytes) -> int:
    return sum(abs(i // N - (v - 1) // N) + abs(i % N - (v - 1) % N)
               for i, v in enumerate(x) if v)


def edges(x: bytes):
    p = x.index(0)
    r, c = divmod(p, N)
    for direction, dr, dc in MOVES:
        if 0 <= r + dr < N and 0 <= c + dc < N:
            j = p + dr * N + dc
            y = bytearray(x)
            y[p], y[j] = x[j], 0
            yield direction, bytes(y)


def follow(x: bytes, path: str):
    values = [score(x)]
    for move in path:
        x = dict(edges(x))[move]
        values.append(score(x))
    return x, values


def component():
    # 只穷尽严格低于 10 的入门分量，在这个分量内不允许跨过门槛。
    seen = {X}
    q = deque([X])
    while q:
        x = q.popleft()
        for _, y in edges(x):
            if y not in seen and score(y) < 10:
                assert score(y) > 4
                q.append(y)
                seen.add(y)
    return seen


def breadth_layer():
    # 每次生成完整下一层，独立查找首次降分深度，不指定答案。
    layer, seen = {X}, {X}
    sizes = [1]
    while True:
        new = {y for x in layer for _, y in edges(x) if y not in seen}
        sizes.append(len(new))
        hits = {y for y in new if score(y) < 4}
        if hits:
            assert len(sizes) - 1 == 13
            for y in hits:
                assert score(y) == 3
                assert all(abs(i // N - (v - 1) // N) + abs(i % N - (v - 1) % N) <= 1
                           for i, v in enumerate(y) if v)
            return sizes, len(hits)
        assert new
        seen.update(new)
        layer = new


def phase(x: bytes, early: bool):
    # 每轮合并重复局面，保留所有合法移动得到的新局面。成功出队动作本身不算展开。
    threshold, expanded = score(x), 0
    q = deque([(x, "")])
    seen = {x}
    while q:
        y, path = q.popleft()
        if not early and score(y) < threshold:
            return y, expanded, path
        expanded += 1
        for direction, z in edges(y):
            if z in seen:
                continue
            seen.add(z)
            if early and score(z) < threshold:
                return z, expanded, path + direction
            q.append((z, path + direction))
    raise AssertionError("本轮未找到估计值更低的局面")


def climb(early: bool):
    x, costs, parts = X, [], []
    while x != GOAL:
        y, c, p = phase(x, early)
        assert score(y) + 1 == score(x)
        x = y
        costs.append(c)
        parts.append(p)
    path = "".join(parts)
    last, values = follow(X, path)
    assert last == GOAL and max(values) == 10 and len(path) == 16
    assert list(map(len, parts)) == [13, 1, 1, 1]
    return costs, path


def greedy(basin: set[bytes], first_in: bool):
    # 两个平局实现分别按生成时间正序、逆序。每次只比较曼哈顿和及确定的平局键。
    order = count(1, 1 if first_in else -1)
    queue = [(score(X), next(order), X, "")]
    seen, expanded = {X}, set()
    cross = first = None
    while queue:
        value, _, x, path = heappop(queue)
        assert value <= 10 and x not in expanded
        if value >= 10 and cross is None:
            assert expanded == basin
            cross = len(expanded)
        expanded.add(x)
        for direction, y in edges(x):
            if y in seen:
                continue
            seen.add(y)
            if score(y) < 4 and first is None:
                first = len(expanded)
            if y == GOAL:
                route = path + direction
                end, values = follow(X, route)
                assert end == GOAL and max(values) == 10
                assert cross is not None and first is not None and cross < first
                return cross, first, len(expanded), len(route)
            heappush(queue, (score(y), next(order), y, path + direction))
    raise AssertionError("未能到达目标")


def main():
    assert score(X) == 4
    print("起点", list(X), flush=True)
    path = "UUULLLULDRRRRDDD"
    end, values = follow(X, path)
    assert end == GOAL and max(values) == 10 and values.index(3) == 13
    print("直接最短路", path, values, flush=True)
    basin = component()
    print("评分严格小于 10 的分量体积", len(basin), flush=True)
    sizes, hits = breadth_layer()
    print("各完整广度层大小", sizes, flush=True)
    print("第 13 层中首次降分的不同局面数", hits, flush=True)
    for early in (True, False):
        costs, route = climb(early)
        print("生成" if early else "出队", "检查，强制爬山每轮展开", costs, "合计", sum(costs), route, flush=True)
    for first in (True, False):
        values = greedy(basin, first)
        print("先进先出" if first else "后进先出", "贪心搜索，门槛前、首次降分、总展开、解长", values, flush=True)


if __name__ == "__main__":
    main()
