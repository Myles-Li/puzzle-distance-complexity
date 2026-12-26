# SPDX-License-Identifier: MIT
"""独立复核图一、局部三循环、固定与逐步调温的有限概率。只用标准库。"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb


def slide(a, n, letter):
    i = a.index(0)
    j = i + dict(U=-n, D=n, L=-1, R=1)[letter]
    if 0 <= j < len(a) and abs(i % n - j % n) <= 1:
        b = list(a)
        b[i], b[j] = b[j], b[i]
        return tuple(b)
    return a


def replay(a, n, word):
    for letter in word:
        b = slide(a, n, letter)
        assert a != b
        a = b
    return a


def cost(a, n):
    return sum(abs(i//n - (v-1)//n)+abs(i % n - (v-1) % n)
               for i, v in enumerate(a) if v)


def picture():
    a = (*range(1,64),0)
    b = replay(a, 8, "L"*6+"ULDR"+"R"*6)
    c = replay(b, 8, "LUULU")
    # 图中使用从 1 开始的行列号。箭头从新位置指回原位置，空格不画箭头。
    arrows = {(i//8+1, i%8+1):((v-1)//8+1, (v-1)%8+1)
              for i,v in enumerate(c) if v and v!=i+1}
    assert arrows == {(8,8):(8,7),(8,7):(7,7),(7,7):(6,7),(6,7):(6,6),(6,6):(5,6),
                      (7,2):(7,1),(7,1):(8,1),(8,1):(7,2)}
    assert cost(c,8)==9 and c.index(0)==37
    assert replay((1,2,3,4,0,5),3,"LURRDLULDRRULLDR")== (3,1,2,4,0,5)


def step(a, letter, coin):
    b = slide(a,2,letter)
    return b if cost(b,2) < cost(a,2) or coin else a


def exact(a, rates, target):
    # 命中后吸收。每次尝试都计入四个方向和接受位，即使实际不使用该位。
    prob = {a:Q(1)}
    for z in rates:
        out = defaultdict(Q)
        for board,w in prob.items():
            for letter in 'UDLR':
                for b,v in [(0,1-z),(1,z)]:
                    x = board if board==target else step(board,letter,b)
                    out[x] += w*v/4
        assert sum(out.values())==1
        prob = out
    return prob.get(target,Q(0))


def check():
    picture()
    target=(1,2,3,0)
    boards=list(permutations(target))
    t=4
    # 在所有 24 个排列上枚举短历史。检查两种独立数法是否相合。
    coeff = {}
    for a in boards:
        c = [0]*(t+1)
        for w in product('UDLR',repeat=t):
            for bits in product([0,1],repeat=t):
                b = a
                for letter,coin in zip(w,bits):
                    if b==target:
                        break
                    b=step(b,letter,coin)
                if b==target:
                    c[sum(bits)]+=1
        for j,v in enumerate(c):
            assert 0<=v<=4**t*comb(t,j)
        coeff[a]=c
    for z in (Q(0),Q(1,5),Q(1,2),Q(1)):
        hits={a:exact(a,[z]*t,target) for a in boards}
        for a in boards:
            assert hits[a]==sum(v*z**j*(1-z)**(t-j) for j,v in enumerate(coeff[a]))/(4**t)
        assert sum(z**cost(a,2)*hits[a] for a in boards)<=t+1
    cols=[sum(c[j] for c in coeff.values()) for j in range(t+1)]
    assert any(all(v*len(boards)<=(t+1)*cols[j] for j,v in enumerate(c)) for c in coeff.values())
    # 固定一条升温方案。用精确分数检查未决定的前缀。
    rates=[Q(1,8),Q(2,8),Q(3,8),Q(5,8)]
    # 以二进制前缀保留未决定的一个值。此处每个时刻使用不同的偏置。
    for a in boards:
        val=exact(a,rates,target)
        for k in (1,2,3,4,5):
            f=2**k
            resolved=[int(z*f) for z in rates]
            good=[Q(p,f-1) for p in resolved]
            lo=Q(f-1,f)**t*exact(a,good,target)
            hi=lo+1-Q(f-1,f)**t
            assert lo<=val<=hi and hi-lo<=Q(t,f)
    print("OK: figure, 16-slide cycle, 24 starts, 98304 histories, five precisions.")


if __name__=='__main__':
    check()
