#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""复算两个取整下界，并穷举检验允许非单调候选名单的计数判据。"""
from itertools import product
from math import factorial
from fractions import Fraction

N = factorial(25) // 2
for game, b, a in [('24p',110135993,70418441877266164),
                   ('Loopover',591542609417,13110813825076)]:
    assert (a-1)*b < N <= a*b
    print(game, '最少', a, '个不同的中间局面')
ratio = Fraction(10**12 * 110135993, N)
assert ratio < Fraction(1,70000)
print('24p 一万亿个中间局面能覆盖的起点少于全部可解起点的七万分之一')

def test(q, a, b):
    return a <= q and all((j <= a) == (j <= b) for j in range(1, q+2))

# 三个不同起点。每个距离和阈值为 0、1 或 2。名单可随阈值任意变化。
trials = 0
for d in product(range(3), repeat=3):
    D = max(d)
    for masks in product(range(8), repeat=3):
        B = [[x for x in range(3) if m >> x & 1] for m in masks]
        if any(all(d[x] <= k for x in B[k]) for k in range(D)):
            continue
        for q in range(len(B[D]), 4):
            hits = [k for k in range(3)
                    if test(q, len(B[k]), sum(d[x] <= k for x in B[k]))]
            assert min(hits) == D
            trials += 1
print('候选集判据通过', trials, '次有限检验')
