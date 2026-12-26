# SPDX-License-Identifier: MIT
"""二进制 D(n)≤k 的投影接线表和整数核验，无需解出大规模实例。"""
from math import isqrt


def prime_after(m):
    for p in range(m+1, 2*m+1):
        if p>2 and all(p % j for j in range(2, isqrt(p)+1)):
            return p
    raise ValueError("要求 m≥2")


def stencil(m):
    """在八进制的指定位置接线。每个输出位只接 0、1 或单个源位。"""
    p = prime_after(m)
    L = 32*p*(m+1)
    E = 116*L
    a = [2*p*(m+i+1)+(i*i % p) for i in range(1,m+1)]
    assert 4*max(a) <= L
    labels = set()

    def put(j, value, variable=None):
        # 变量为空表示常数，否则把这个八进制数位的 1 都接相应输入。
        assert j not in labels and 0 < value <= 7
        labels.add(j)
        return [0 if variable is None else variable+1, value << (3*j)]

    def collect(lines):
        masks = [0]*(m+1)
        for k, mask in lines:
            masks[k] |= mask
        return masks

    nlines = [put(40*L,1)]
    for i, f in enumerate(a):
        nlines.extend([put(38*L+f,1), put(38*L-f,1,i)])
    labels.clear()
    klines = [put(120*L,1)]
    for i, f in enumerate(a):
        klines.extend([put(118*L+f,3), put(118*L-f,3,i), put(E+2*f,3)])
        for g in a[i+1:]:
            klines.extend([put(E+g-f,6,i), put(E+g+f,6)])
    assert min(labels)-E > p and (6*m+3).bit_length() <= 3*p
    return L, E, collect(nlines), collect(klines)


def apply(masks, x):
    z = masks[0]
    for i, add in enumerate(masks[1:]):
        if (x >> i) & 1:
            assert not (z & add)
            z |= add
    return z


def verify(m):
    L,E,ns,ks = stencil(m)
    u = 1 << (3*E)
    tests = 0
    for x in range(1 << m):
        n = apply(ns,x)
        top = apply(ks,x)
        w = x.bit_count()
        assert n.bit_length() == 120*L+1
        assert 23*n.bit_length() < 8*(3*E)  # n^(23/8) < U
        cube = n**3
        assert 0 <= cube - top - 6*w*u < u
        # 用以二为底的字长压住自然对数。两端保留误差 u。
        lo, hi = cube-3*n-2, cube+4161*n*n*n.bit_length()
        assert cube-u <= lo and hi <= cube+u
        for t in range(m):
            k = top | ((6*t+3) << (3*E))
            assert k.bit_length() + n.bit_length() + 1 == 480*L+3
            if w <= t:
                assert hi + u <= k
            else:
                assert k + u <= lo
            tests += 1
    print(f"{m} 位，输出长度 {480*L+3}，枚举核过 {tests} 组输入及门限。",flush=True)


if __name__ == '__main__':
    for m in range(2,8):
        verify(m)

