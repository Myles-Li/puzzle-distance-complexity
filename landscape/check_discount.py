# SPDX-License-Identifier: MIT
"""只核验一道三个数字块循环错位的 24p。用双向搜索求出精确距离，并对区间内及其相邻的局面运行 A* 与 IDA*。"""

from __future__ import annotations

from collections import Counter
from itertools import permutations
from typing import Callable

from check_atlas import backwards, inward, sphere, steps

Board = bytes
Score = Callable[[Board], int]


def fixture():
    # 从两端量出半径八的球。每个最短解的正中点恰落在两个球的交集中。
    goal = bytes((*range(1, 25), 0))
    table = bytearray(goal)
    table[0], table[1], table[5] = 2, 6, 1
    start = bytes(table)
    left, right = sphere(start, 5, 8), sphere(goal, 5, 8)
    meet = set(left) & set(right)
    assert min(left[x]+right[x] for x in meet) == 16
    paths = {backwards(a)+b for x in meet for a in inward(x, 5, left)
             for b in inward(x, 5, right)}
    distance: dict[Board, int] = {}
    for path in paths:
        x = start
        assert len(path) == 16
        for i, step in enumerate(path):
            assert distance.setdefault(x, 16-i) == 16-i
            x = dict(steps(x, 5))[step]
        assert x == goal
        distance[x] = 0
    interval = set(distance)
    # 若从区间内的局面走一步后离目标更近，则必也在最短路区间内。
    # 每次移动都改变空格所在行列编号之和的奇偶性，离目标的实际距离只能增减一步。
    for x in interval:
        for _, y in steps(x, 5):
            if y in interval:
                assert abs(distance[y]-distance[x]) == 1
            else:
                assert distance.setdefault(y, distance[x]+1) == distance[x]+1
    return start, goal, paths, interval, distance


def astar(s: Board, t: Board, score: Score, scale: int, deep: bool):
    # 每个局面只保留已发现的最小深度。若后来发现更短的路径，可以重新展开。
    waiting, seen, done = {s: 0}, {s: 0}, []
    while waiting:
        def order(x):
            g = waiting[x]
            return (scale*g + score(x), -g if deep else g)

        x = min(waiting, key=order)
        g = waiting.pop(x)
        if x == t:
            assert g == 16
            return done
        done.append(x)
        for _, y in steps(x, 5):
            if y not in seen or seen[y] > g+1:
                waiting[y] = seen[y] = g+1
    raise AssertionError("无解")


def ida(s: Board, t: Board, score: Score, scale: int, prune: bool, order: tuple[str, ...]):
    rounds = []
    bound = score(s)
    while True:
        log = []
        visits = {s}
        next_bound = None

        def visit(x, path):
            nonlocal next_bound
            f = scale*len(path) + score(x)
            if f > bound:
                next_bound = f if next_bound is None else min(next_bound, f)
                return False
            if x == t:
                assert len(path) == 16
                return True
            log.append((path, x))
            options = dict(steps(x, 5))
            for cmd in order:
                if cmd not in options:
                    continue
                y = options[cmd]
                if prune:
                    if y in visits:
                        continue
                    visits.add(y)
                if visit(y, path+cmd):
                    return True
                if prune:
                    visits.remove(y)
            return False

        success = visit(s, "")
        rounds.append((bound, log))
        if success:
            return rounds
        assert next_bound is not None and next_bound > bound
        bound = next_bound


def replay():
    s, t, paths, interval, distance = fixture()
    partial = {p[:i] for p in paths for i in range(16)}
    assert len(paths) == 20 and len(interval) == 198 and len(partial) == 249
    print("最短解、区间内的局面、真前缀、含相邻局面的距离表", len(paths), len(interval), len(partial), len(distance))
    widths = Counter(map(len, partial))
    print("最短解真前缀数（按深度）", [widths[i] for i in range(16)])
    # 两步以内的严格折扣分为两段；超过一步时多出一轮，剪去距目标恰一步的真前缀。
    short = {p for p in partial if len(p) < 15}
    early = {x for x in interval if distance[x] >= 2}
    assert len(short) == 229 and len(early) == 195
    for scale, cutback in ((1, 1), (2, 1), (2, 2), (2, 3), (17, 1), (17, 33)):
        def score(x):
            return max(0, distance[x]*scale-cutback)

        for deep in (False, True):
            done = astar(s, t, score, scale, deep)
            assert len(done) == 197 and set(done) == interval - {t}
        variants = 0
        for prune in (False, True):
            for order in permutations("ULDR"):
                rounds = ida(s, t, score, scale, prune, order)
                assert len(rounds) == 2 + int(cutback > scale)
                if cutback > scale:
                    first, small = rounds[0]
                    assert first == 16*scale-cutback
                    assert len(small) == 229 and {p for p, _ in small} == short
                    assert {x for _, x in small} == early
                cut, old = rounds[-2]
                finish, new = rounds[-1]
                assert (cut, finish) == (16*scale-min(cutback, scale), 16*scale)
                assert len(old) == 249 and {p for p, _ in old} == partial
                assert {x for _, x in old} == interval - {t}
                assert len(new) == len({x for _, x in new}) == 16
                assert {p for p, _ in new} <= partial
                variants += 1
        print(f"尺度 {scale}，折扣 {cutback}，A* 两种次序均展开 197，IDA* {variants} 种设置")
        print("  逐轮阈值", [bound for bound, _ in rounds],
              "展开数", [len(log) for _, log in rounds],
              "不同局面", [len({x for _, x in log}) for _, log in rounds])
    print("折扣至多一步共展开 265 次，超过一步且低于两步共展开 494 次，二者全程均有 197 个不同局面。")


if __name__ == "__main__":
    replay()

