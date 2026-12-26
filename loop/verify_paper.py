# SPDX-License-Identifier: MIT
"""独立检查正文各图的端点限制，并在编号互不相同的正方形网格上逐步执行相应解法。"""
from functools import lru_cache
from itertools import permutations, product
from collections import Counter

from loop_algorithms import action, inv, then
from loop_reduction import edge, incidence, places, target, word_for


def optimum_orders(m, edges):
    """对子集和起点做动态规划，不预先指定最少段数或端点。"""
    @lru_cache(None)
    def dp(mask, first):
        rest = [j for j in range(m) if j != first and (mask >> j) & 1]
        if not rest:
            return 1, (first,)
        optimum, tail = min(
            (score + int(edge(first, j) not in edges), path)
            for j in rest
            for score, path in [dp(mask ^ (1 << first), j)]
        )
        return optimum, (first,) + tail

    return [dp((1 << m)-1, i) for i in range(m)]


def graph(x, y, twin=False):
    """每个三点替身有一处连接点。0 对应整条路径，1 对应断开一条边。"""
    e = {(0, 1)}
    ports = [[0], []]
    k = 2
    for side_id, bits in enumerate((x, y)):
        for bit in bits:
            ports[side_id].append(k+1)
            if not bit:
                e.add((k, k+1))
            e.add((k+1, k+2))
            k += 3
    if twin:
        ports[1].append(k)
        e.add((k, k+1))
        k += 2
    e.update(edge(i, j) for i in ports[0] for j in ports[1])
    return k, e


def check_board(m, edges, cap, i, value, pi, plus):
    """反向生成候选解，指定标记 i 的私有列在首步，逐格核对编号。"""
    bits = incidence(m, edges, cap)
    n, rows = places(m, cap, plus=plus)
    P = target(n, bits, rows)
    labels = tuple(range(n*n))
    assert pi[0] == i
    c = min(bits[i] - set().union(*(bits[j] for j in range(m) if j != i)))
    w = word_for(bits, rows, pi[::-1])
    j = len(w)-1-w[::-1].index((1, c, -1))
    assert all(axis == 1 for axis, _, _ in w[j:])
    w.append(w.pop(j))
    solution = inv(w)
    assert solution[0] == (1, c, 1)
    assert action(n, w) == P
    assert then(P, action(n, solution)) == labels
    assert len(w) == (3*cap-2)*m+2*value
    return len(w)


def small_lift():
    m, edges, cap = 2, {(0, 1)}, 2
    n, rows = places(m, cap)
    bits = incidence(m, edges, cap)
    w = [(1, 1, 1), (1, 0, 1), (0, 0, 1), (0, 3, 1), (1, 2, 1),
         (1, 1, -1), (0, 6, 1), (0, 9, 1), (1, 2, -1), (1, 0, -1)]
    P = target(n, bits, rows)
    assert action(n, w) == P
    assert then(P, action(n, inv(w))) == tuple(range(n*n))
    assert P[n*12] == n*12+1 and P[n*12+1] == 2 and P[12] == 12*n
    assert len(w) == 10
    print("两点例　n=13，4 条长度 13 的圈，10 步，169 个标签均已复查。")
    # 直接从两种顺序及每段的排列产生全部正规词，逐格核对目标编号，核对字面去重计数。
    all_words = set()
    firsts = Counter()
    for i, j in ((0, 1), (1, 0)):
        blocks = [[(1, 0, 1), (1, i+1, 1)], [(0, i*6, 1), (0, i*6+3, 1)],
                  [(1, i+1, -1), (1, j+1, 1)], [(0, j*6, 1), (0, j*6+3, 1)],
                  [(1, 0, -1), (1, j+1, -1)]]
        for choice in product(*(permutations(block) for block in blocks)):
            word = tuple(s for block in choice for s in block)
            assert word not in all_words and action(n, word) == P
            solution = inv(word)
            assert then(P, action(n, solution)) == tuple(range(n*n))
            all_words.add(word)
            firsts[solution[0]] += 1
    assert len(all_words) == 64
    assert firsts == Counter({(1, 0, 1): 32, (1, 1, 1): 16, (1, 2, 1): 16})
    print("两点例　64 条正规复原词全部不同，第 0、1、2 列下移开局分别占 32、16、16 条。")


def compare():
    tests = words = 0
    for twin in [False, True]:
        for a, b in [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (2, 0), (2, 1), (1, 2)]:
            for bits in product([0, 1], repeat=a+b):
                x, y = bits[:a], bits[a:]
                u, v = sum(x), sum(y)
                m, edges = graph(x, y, twin)
                dp = optimum_orders(m, edges)
                p = min(score for score, _ in dp)
                assert p == a+b+max(u+1, v+int(twin))
                assert (dp[0][0] == p) == (u+1 > v+int(twin))
                if twin:
                    assert (dp[m-2][0] == p) == (v > u)
                tests += 1
                if a == b == 1:
                    cap = 5
                    d = (3*cap-2)*m+2*p
                    selected = [0] + ([m-2] if twin else [])
                    flags = []
                    for i in selected:
                        cost, path = dp[i]
                        flags.append(check_board(m, edges, cap, i, cost, path, 2) == d)
                        words += 1
                    print(f"双侧标记={int(twin)}　u={u} v={v} m={m} pc={p} d={d} "
                          f"端点限定段数={[dp[i][0] for i in selected]} 允许指定开局={flags}")
    print(f"通过　独立端点动态规划 {tests} 图，逐步核对 {words} 组移动序列中的每个编号。")
    print("以上核对只需测试构造出的移动序列。关于最少步数以及任意移动序列的下界，请参阅正文证明。")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("复核脚本请勿加 -O，以免关闭断言。")
    small_lift()
    compare()
