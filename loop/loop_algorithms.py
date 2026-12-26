# SPDX-License-Identifier: MIT
"""普通 Loopover 的精确小参数搜索、边长压缩及近似构造。

置换 P 是从初始标号到新位置的扁平数组，行列均从零开始。
一条移动是 (0或1, 线号, 正负1)。0 表示横移，1 表示竖移。
"""
from collections import Counter
from itertools import product
from math import isqrt


def inv(word):
    return [(axis, i, -s) for axis, i, s in reversed(word)]


def action(n, word):
    """用真实的整行整列转动执行词，最后把格位到标号的数组取逆。"""
    b = list(range(n * n))
    for axis, i, s in word:
        if axis not in (0, 1) or not 0 <= i < n or abs(s) != 1:
            raise ValueError("只有单位行列移动合法")
        sl = slice(i, None, n) if axis else slice(i * n, (i + 1) * n)
        line = b[sl]
        b[sl] = line[-s:] + line[:-s]
    return inverse(b)


def inverse(p):
    out = [0] * len(p)
    for i, j in enumerate(p):
        out[j] = i
    return tuple(out)


def then(p, q):
    return tuple(q[i] for i in p)


def side(p):
    n = isqrt(len(p))
    if n <= 0 or n * n != len(p) or set(p) != set(range(n * n)):
        raise ValueError("输入须为非空正方形网格上的一个排列")
    return n


def delta(a, b, n):
    """从 a 到 b 的最短有号环移量，正好半圈取正。"""
    t = (b - a) % n
    return t if 2 * t <= n else t - n


def distance(n, p, q):
    return abs(delta(p // n, q // n, n)) + abs(delta(p % n, q % n, n))


def median_shifts(n, p):
    """k<n/2 时每行、列的净偏移有严格多数见证。"""
    def winner(g):
        (v, f), = Counter(g).most_common(1)
        return v if 2 * f > n else None
    h = [winner(delta(c, p[r*n+c] % n, n) for c in range(n)) for r in range(n)]
    v = [winner(delta(r, p[r*n+c] // n, n) for r in range(n)) for c in range(n)]
    if None in h or None in v:
        return None
    return h, v


def marks(n, p, h, v):
    rows, cols = set(), set()
    for a, b in enumerate(p):
        r, c = divmod(a, n)
        if b != (r + v[c]) % n * n + c:
            rows.add(r)
        if b != r * n + (c + h[r]) % n:
            cols.add(c)
    return rows, cols


def hood(n, s, a):
    if not s:
        return set()
    if 2*a+1 >= n:
        return set(range(n))
    return {(i+j) % n for i in s for j in range(-a, a+1)}


def profile(p, k):
    """返回必要条件与候选线号。失败只排除 k 步内的走法。"""
    n = side(p)
    if k < 0:
        return None
    if n <= 2*k:
        raise ValueError("此处仅对 n>2k 提取多数信息")
    hv = median_shifts(n, p)
    if hv is None or sum(map(abs, hv[0]+hv[1])) > k:
        return None
    if any(distance(n, i, j) > k for i, j in enumerate(p)):
        return None
    h, v = hv
    sr, sc = marks(n, p, h, v)
    a = 2*k*k
    for s in [sr, sc]:
        if len(s) > k*(2*k+1):
            return None
        if len(hood(n, s, a+2*k)) > k*(2*(a+3*k)+1):
            return None
    rows, cols = hood(n, sr, a), hood(n, sc, a)
    if max(len(rows), len(cols)) > k*(2*(a+k)+1):
        return None
    return h, v, sr, sc, rows, cols


def candidates(p, k):
    n = side(p)
    if k < 0:
        return None
    if n <= 2*k:
        rows = cols = set(range(n))
    else:
        pr = profile(p, k)
        if pr is None:
            return None
        rows, cols = pr[-2:]
    return [(axis, i, s) for axis, lines in enumerate((rows, cols))
            for i in sorted(lines) for s in [-1, 1]]


def exact(p, k):
    """枚举所有必要线上的词，可用作小样本判定器。"""
    p = tuple(p)
    n = side(p)
    ops = candidates(p, k)
    if ops is None:
        return None
    for l in range(k+1):
        for w in product(ops, repeat=l):
            if action(n, w) == p:
                return list(w)
    return None


def axis_compress(n, n2, S, radius):
    """按环序保留每个标记左右 radius 距离内的坐标。"""
    s = sorted(S)
    gaps = [v-u for u, v in zip(s, s[1:]+[s[0]+n])]
    newg = [min(g, 2*radius+1) for g in gaps]
    extra = n2 - sum(newg)
    assert extra >= 0
    for i, g in enumerate(gaps):
        plus = min(extra, g-newg[i])
        newg[i] += plus
        extra -= plus
    assert extra == 0
    f, anchor = {}, 0
    for v, g in zip(s, newg):
        for off in range(-radius, radius+1):
            i, j = (v+off) % n, (anchor+off) % n2
            value = f.setdefault(i, j)
            assert value == j
        anchor += g
    assert len(set(f.values())) == len(f)
    return f


def small_kernel(answer):
    """步数上限为 0 时，恒等排列和非恒等排列分别代表肯定与否定答案。"""
    return ((0, 1, 2, 3) if answer else (1, 0, 2, 3)), 0, None


def kernel(p, k):
    """返回等价的初始局面、步数和坐标映射。压缩后仍按普通 Loopover 的规则每次循环移动一格。"""
    n = side(p)
    if k <= 0:
        return small_kernel(k == 0 and tuple(p) == tuple(range(n*n)))
    if n <= 2*k:
        return tuple(p), k, None
    pr = profile(p, k)
    if pr is None:
        return small_kernel(False)
    h, v, sr, sc, _, _ = pr
    if not sr or not sc:
        # 单轴净和已给出精确距离 t，用较小网格中一行的循环移动保留这个距离。
        t = sum(map(abs, h+v))
        if t > k:
            return small_kernel(False)
        return action(2*k+1, [(0, 0, 1)]*t), k, None
    b = 2*k*k+k
    radius = b+k
    n2 = max(2*k*(2*k+1)+2*k+1, len(hood(n, sr, radius)), len(hood(n, sc, radius)))
    if n <= n2:
        return tuple(p), k, None
    fr = axis_compress(n, n2, sr, radius)
    fc = axis_compress(n, n2, sc, radius)
    h2, v2 = [0]*n2, [0]*n2
    for i in sr:
        h2[fr[i]] = h[i]
    for i in sc:
        v2[fc[i]] = v[i]
    # 先给外围规定纯横或纯竖位移，再替换两个内层邻域的笛卡尔积。
    p2 = [((r+v2[c]) % n2)*n2 + (c+h2[r]) % n2
          for r in range(n2) for c in range(n2)]
    for r in hood(n, sr, b):
        for c in hood(n, sc, b):
            u, v0 = divmod(p[r*n+c], n)
            p2[fr[r]*n2+fc[c]] = fr[u]*n2+fc[v0]
    if len(set(p2)) != n2*n2:
        return small_kernel(False)
    return tuple(p2), k, (fr, fc)


def remap(w, fs):
    return [(a, fs[a][i], s) for a, i, s in w]


def cycles(p):
    seen = set()
    for u in range(len(p)):
        if u in seen or p[u] == u:
            continue
        x, cyc = u, []
        while x not in seen:
            seen.add(x)
            cyc.append(x)
            x = p[x]
        yield cyc


def odd(p):
    return sum(len(c)-1 for c in cycles(p)) % 2 == 1


def path_edges(n, a, b):
    """在环面上取从 a 到 b 的最短格路。"""
    r, c = divmod(a, n)
    u, v = divmod(b, n)
    out = []
    x = a
    dr, dc = delta(r, u, n), delta(c, v, n)
    for _ in range(abs(dr)):
        r = (r+(1 if dr > 0 else -1)) % n
        y = r*n+c
        out.append((x, y))
        x = y
    for _ in range(abs(dc)):
        c = (c+(1 if dc > 0 else -1)) % n
        y = r*n+c
        out.append((x, y))
        x = y
    return out


def orient(n, x, y):
    """输出把相邻格 x 送到 y 所需的一步。"""
    r, c = divmod(x, n)
    u, v = divmod(y, n)
    if r == u:
        return 0, r, delta(c, v, n)
    assert c == v
    return 1, c, delta(r, u, n)


def local_pair(n, a, b, c):
    """按时间先交换 a,b，再交换 b,c。两次邻边换位的积可由真实走法实现。"""
    if a == c:
        return []
    ab, cb = orient(n, a, b), orient(n, c, b)
    if ab[0] == cb[0]:
        r, col = divmod(b, n)
        z = (r+1) % n*n+col if ab[0] == 0 else r*n+(col+1) % n
        return local_pair(n, a, b, z)+local_pair(n, z, b, c)
    return [cb, ab]+inv([cb])+inv([ab])


def triple(n, a, b, c):
    """共享中心 b 的任意两换位，先用最短路径展开两条回文序列。"""
    e, f = path_edges(n, b, a), path_edges(n, b, c)
    assert e and f
    swaps = e + e[-2::-1] + f + f[-2::-1]
    w = []
    for i in range(0, len(swaps), 2):
        s, t = map(set, swaps[i:i+2])
        if s == t:
            continue
        block, = s & t
        first, = s - t
        last, = t - s
        w += local_pair(n, first, block, last)
    return w


def pairs(n, reps, mode):
    if not reps:
        return []
    if mode == 'optimal':
        # 仅此模式需要可选的 networkx。默认的分带方案仅使用标准库。
        import networkx as nx
        g = nx.Graph()
        for i, a in enumerate(reps):
            for b in reps[i+1:]:
                g.add_edge(a, b, weight=2*n-distance(n, a, b))
        return sorted(nx.max_weight_matching(g, maxcardinality=True))
    assert mode == 'strips'
    strips = isqrt(len(reps)-1)+1
    order = sorted(reps, key=lambda x: ((x//n)*strips//n, x % n, x//n))
    return list(zip(order[::2], order[1::2]))


def solve_even(n, p, mode):
    w, pending = [], {}
    assert not odd(p)
    for c in cycles(p):
        i = len(c)-1
        while i >= 2:
            w += triple(n, c[i], c[i-1], c[i-2])
            i -= 2
        if i:
            pending[c[0]] = c[1]
    for a, c in pairs(n, list(pending), mode):
        b, d = pending[a], pending[c]
        w += triple(n, b, a, c)+triple(n, a, c, d)
    return w


def approximate(p, mode='strips'):
    """默认给出 O(n) 倍近似。可选匹配模式还得到 O(最优长度) 倍保证。"""
    n = side(p)
    fix = []
    if odd(p):
        if n % 2:
            return None
        fix = [(0, 0, 1)]
    q = then(p, action(n, fix))
    best = solve_even(n, q, mode)+inv(fix)
    hv = median_shifts(n, p)
    if hv is not None:
        tail = [(a, i, 1 if t > 0 else -1)
                for a, shifts in enumerate(hv) for i, t in enumerate(shifts)
                for _ in range(abs(t))]
        if len(tail) < len(best):
            q = then(p, inverse(action(n, tail)))
            if not odd(q):
                w = solve_even(n, q, mode)+tail
                if len(w) < len(best):
                    best = w
    return best

