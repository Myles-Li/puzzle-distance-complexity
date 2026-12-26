#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""有限交叉检查。独立构造小图，核对所有合法填法，求最小路径覆盖，再按 Loopover 的规则逐步复原。"""
from __future__ import annotations
from array import array
from itertools import product
import argparse
import json
from pathlib import Path

def instance(bits, restricted):
    # 连通链含两个固定叶。缺失一个选择点必然使该点前的顶点变成第三个叶。
    q = len(bits)
    b = 4*q+2
    core, switches = [], []
    prev = 0
    for i in range(q):
        r = 1+4*i
        a, z, t, pin = r+1, r+2, r+3, b+i
        core.extend([(prev,r), (r,pin), (a,z), (z,t)])
        if i != restricted:
            core.append((a,t))
        switches.append((pin,a,z))
        prev = t
    core.append((prev,b-1))
    graph = core+[(pin,z if bit else a) for bit,(pin,a,z) in zip(bits,switches)]
    # 原始边列为 0/1 关联数，选择列有三个非零数，附带一列空列。
    cols = [{i:1,j:1} for i,j in core]
    for bit,(pin,a,z) in zip(bits,switches):
        cols.extend([{pin:-1 if bit else 1, a:1, z:-1},{}])
    m = b+q
    vec = [tuple(c.get(v,0) for c in cols) for v in range(m)]
    weight = [sum(map(abs,w)) for w in vec]
    linked = {frozenset(e) for e in graph}
    assert len(linked)==len(graph)
    assert all(sum(v in e for e in graph)<=4 for v in range(m))
    for i in range(m):
        for j in range(i):
            dist = sum(abs(a-z) for a,z in zip(vec[i],vec[j]))
            assert dist == weight[i]+weight[j]-2*(frozenset([i,j]) in linked)
    bands = [[6*(8*i+j) for j in range(8)] for i in range(b)]
    bands += [[6*(8*b+i)] for i in range(q)]
    H = 8*b+q
    K = H+2*(sum(weight)-m)+2
    assert len(cols)<=H
    return 6*H+1, K, bands, vec, linked


def optimum(m, linked):
    # 按顶点子集和末端进行精确动态规划，转移到不相邻点时另开一段。
    extra = [[int(frozenset((i,j)) not in linked) for j in range(m)] for i in range(m)]
    dp = [{} for _ in range(1 << m)]
    for i in range(m):
        dp[1 << i][i] = (1,(i,))
    for mask in range(1,1 << m):
        for j in range(m):
            if mask >> j & 1:
                continue
            dp[mask | 1 << j][j] = min(
                (v+extra[i][j],seq+(j,)) for i,(v,seq) in dp[mask].items())
    return min(dp[-1].values())


def initial(n, bands, vec):
    # 直接由题面定出每条弯行环，与构造最短字的代码分开。
    board = array('I', range(n*n))
    for rows,v in zip(bands,vec):
        w = list(v)+[0]*(n-len(v))
        for r in rows:
            loop = [((r-t)%n)*n+c for c,t in enumerate(w)]
            for p,u in zip(loop,loop[1:]+loop[:1]):
                board[u] = p
    assert sorted(board)==list(range(n*n))
    return board


def steps(order, bands, vec):
    zero = (0,)*len(vec[0])
    old = zero
    for i in (*order,None):
        new = zero if i is None else vec[i]
        for c,(a,b) in enumerate(zip(old,new)):
            for _ in range(abs(a-b)):
                yield 'V',c,1 if b>a else -1
        if i is not None:
            for r in bands[i]:
                yield 'H',r,1
        old = new


def solve(n, start, route):
    # 从目标生成的字逐步取逆，直接在数组上做实际的单位滑动。
    board = start[:]
    for axis,idx,d in reversed(route):
        assert 0<=idx<n and abs(d)==1
        k = slice(idx*n,(idx+1)*n,1) if axis=='H' else slice(idx,None,n)
        line = board[k]
        board[k] = line[d:]+line[:d]
    assert all(x==p for p,x in enumerate(board))


def check(q, restricted):
    tables, costs = {}, []
    for bits in product((0,1), repeat=q):
        n,K,bands,vec,graph = instance(bits,restricted)
        pc,order = optimum(len(vec),graph)
        assert pc==1+(0 if restricted is None else bits[restricted])
        table = initial(n,bands,vec)
        route = list(steps(order,bands,vec))
        assert len(route)==K+2*(pc-1)<n
        solve(n,table,route)
        tables[bits]=table
        costs.append(len(route))
    # 候选表只有分歧处可选。逐格穷尽，保留每个标签恰用一次的填法。
    a,b = tables[(0,)*q],tables[(1,)*q]
    seats = [p for p in range(n*n) if a[p]!=b[p]]
    assert len(seats)==3*q
    allowed = sorted(a[p] for p in seats)
    choices = {t for t in product(*[(a[p],b[p]) for p in seats]) if sorted(t)==allowed}
    fixed = set(range(n*n)).difference(seats)
    for t in tables.values():
        assert all(t[p]==a[p] for p in fixed)
    assert len(choices)==2**q
    assert choices=={tuple(t[p] for p in seats) for t in tables.values()}
    for x,t in tables.items():
        for y,u in tables.items():
            assert sum(t[p]!=u[p] for p in seats)==3*sum(i!=j for i,j in zip(x,y))
    return dict(q=q,n=n,K=K,restricted=restricted,costs=costs,cells=seats,
                candidates=2**len(seats),permutations=len(choices))


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--save',action='store_true')
    if not __debug__:
        raise RuntimeError('请关闭优化模式')
    cases = [check(q,t) for q in (0,1,2) for t in (None,*range(q))]
    f = Path(__file__).with_suffix('.json')
    if p.parse_args().save:
        f.write_text(json.dumps(cases,indent=2)+'\n',encoding='utf-8')
    assert cases==json.loads(f.read_text(encoding='utf-8-sig'))
    print(json.dumps(cases,ensure_ascii=False))

