# SPDX-License-Identifier: MIT
"""无向图路径覆盖到普通 Loopover 的映射与解码。
每格的编号互不相同。移动序列从目标局面出发，最后得到给定的排列。
"""
from collections import Counter
from loop_algorithms import action, delta


def edge(a, b):
    return min(a, b), max(a, b)


def cost_of_order(edges, order, cap):
    m = len(order)
    assert sorted(order) == list(range(m))
    breaks = sum(edge(a, b) not in edges for a, b in zip(order, order[1:]))
    return (3*cap-2)*m + 2*(1+breaks)


def incidence(m, edges, cap):
    """以私有位补足指定汉明重量，返回各点的 1 位集合。"""
    assert m > 0 and cap >= 2
    bits = [set() for _ in range(m)]
    for j, (a, b) in enumerate(sorted(edges)):
        assert 0 <= a < b < m
        bits[a].add(j)
        bits[b].add(j)
    i = len(edges)
    for x in bits:
        assert len(x) <= cap
        while len(x) < cap:
            x.add(i)
            i += 1
    assert i == m*cap-len(edges)
    return bits


def places(m, cap, plus=0):
    """每个顶点 cap 个相隔三行的副本。"""
    total = m*cap
    n = 3*total+1+plus
    return n, [[3*(i*cap+j) for j in range(cap)] for i in range(m)]


def target(n, bits, rows):
    """直接按 n 圈定义生成排列，不用走法回放。"""
    p = list(range(n*n))
    for x, lines in zip(bits, rows):
        for r in lines:
            for c in range(n):
                d = (c+1) % n
                a, b = (r-(c in x)) % n, (r-(d in x)) % n
                assert p[n*a+c] == n*a+c
                p[n*a+c] = n*b+d
    return tuple(p)


def word_for(bits, rows, order):
    """按给定顶点顺序只改变化的位。"""
    w, prev = [], set()
    for u in order:
        x = bits[u]
        w.extend((1, c, 1 if c in x else -1) for c in sorted(prev ^ x))
        w.extend((0, r, 1) for r in rows[u])
        prev = x
    w.extend((1, c, -1) for c in sorted(prev))
    return w


def decode(n, bits, rows, w, check=True):
    """按移动顺序解读任意可行的移动序列。check=False 时省去完整的回放。"""
    if check:
        assert action(n, w) == target(n, bits, rows)
    m, cap = len(bits), len(rows[0])
    if len(w) >= 3*m*cap:
        return list(range(m)), {'over': True}
    h = Counter(i for a, i, _ in w if a == 0)
    v = Counter(i for a, i, _ in w if a == 1)
    assert sum(h.values()) + sum(v.values()) == len(w)
    cost_h = Counter()
    cost_v = Counter()
    for a, i, s in w:
        (cost_v if a else cost_h)[i] += s
    selected = set(sum(rows, []))
    assert all(cost_h[i] == (i in selected) and cost_v[i] == 0 for i in range(n))
    keep = set(range(n)) - {c for c in v if v[c] >= 4}
    target_lines = {}
    for u in range(m):
        for r in rows[u]:
            if sum(h[(r+i) % n] for i in range(-1, 2)) == 1:
                target_lines[r] = u
                break
    y = [0]*n
    order = []
    for a, i, s in w:
        if a == 1:
            y[i] += s
        elif i in target_lines:
            u = target_lines[i]
            assert s == 1 and all(y[c] == (c in bits[u]) for c in keep)
            order.append(u)
    assert len(order) == len(set(order))
    dropped = sorted(set(range(m)) - set(order))
    order.extend(dropped)
    pay = sum(h.values()) - m*cap
    assert pay >= 2*cap*len(dropped)
    assert len(word_for(bits, rows, order)) <= len(w)
    return order, {'deleted_columns': n-len(keep),
                   'missing_vertices': len(dropped), 'extra_horizontal': pay}


def formula_graph(nvars, clauses, values=None):
    """公式改写、变量链、保护点和二路径证书。

    clauses 为有号下标的元组列表，变量从 1 开始。
    values 为空时生成通用二路径覆盖，否则验证给定赋值并生成 Hamilton 路。
    """
    assert clauses and nvars > 0
    t = nvars+1
    phi = []
    for j, literals in enumerate(clauses):
        assert 1 <= len(literals) <= 3 and all(1 <= abs(a) <= nvars for a in literals)
        a, b, c = list(literals) + [literals[-1]]*(3-len(literals))
        z = t+j+1
        phi += [(t, a, z), (-z, b, c)]
    phi.append((-t,))
    fallback = values is None
    val = [False] + ([False]*nvars if fallback else list(values)) + [fallback]
    for j in range(len(clauses)):
        a = phi[2*j][1]
        val.append(False if fallback else val[abs(a)] != (a > 0))
    occ = [[] for _ in range(len(val))]
    chosen = set()
    ok = set()
    for j, clause in enumerate(phi):
        for x in clause:
            i = abs(x)
            if j not in ok and val[i] == (x > 0):
                chosen.add((i, len(occ[i])))
                ok.add(j)
            occ[i].append((j, x > 0))
    assert len(ok) == len(phi)-int(fallback)
    # 有向点依次编号，先放子句，随后是连接点和各变量行。
    p = len(phi)
    cur = p+len(val)
    arcs = set()
    walk = [p]
    for i in range(1, len(val)):
        left = cur
        cur += 2
        chain = [left, left+1]
        route = list(chain)
        for s, (cl, positive) in enumerate(occ[i]):
            a, b, g = cur, cur+1, cur+2
            cur += 3
            chain += [a, b, g]
            if positive:
                arcs.update([(a, cl), (cl, b)])
            else:
                arcs.update([(b, cl), (cl, a)])
            route += [a]+([cl] if (i, s) in chosen else [])+[b, g]
        right = cur
        cur += 1
        chain.append(right)
        route.append(right)
        arcs.update([(p+i-1, left), (p+i-1, right), (left, p+i), (right, p+i)])
        for u, v in zip(chain, chain[1:]):
            arcs.update([(u, v), (v, u)])
        walk += route if val[i] else route[::-1]
        walk.append(p+i)
    assert all((a, b) in arcs for a, b in zip(walk, walk[1:]))
    if fallback:
        walk.append(len(phi)-1)
    assert sorted(walk) == list(range(cur))
    # 每个有向点用入、中、出三个无向点替代。
    edges = {edge(3*a+2, 3*b) for a, b in arcs}
    for u in range(cur):
        edges.update([(3*u, 3*u+1), (3*u+1, 3*u+2)])
    order = [3*u+i for u in walk for i in range(3)]
    m = 3*cur
    assert max(Counter(v for e in edges for v in e).values()) <= 4
    assert cost_of_order(edges, order, 4) == 10*m+2+2*int(fallback)
    return m, edges, order

