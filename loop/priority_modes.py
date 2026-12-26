# SPDX-License-Identifier: MIT
"""独立枚举全部布尔模式，核对两层选择的同时可行性和唯一性。

不调用 Lean，不将想证明的选择顺序写入生成器。用大整数的每一位表示一个完整
模式，从根同步追踪所有模式，逐个端口检验访问时序。只将时序检查的结果用于筛选。
"""
from __future__ import annotations

import argparse
from itertools import product
from pathlib import Path
import json


def require(test, message):
    if not test:
        raise RuntimeError(message)


def generate(v, rows):
    """槽位 2*i+b 表示第 i 个变量要求布尔值 b，枢轴零是保底门。"""
    p = 2*v + 1
    checks = [(0,tuple(a+1 for a in row)) for row in rows]
    for i in range(v):
        a, b = 2*i+1, 2*i+2
        checks.extend([(0,(a,b,b)), (1,(a,b,0))])
    h = len(checks)
    t = p + 2*h
    l = 3*t + 10*h + 1

    def call(g, i):
        return 1 + 3*g + i

    def clock(c, i):
        return 1 + 3*t + 2*c + i

    def mark(g, i, b):
        return clock(h+2*(g-p)+i,b)

    seq = [[call(g,2)] for g in range(t)]
    root = [0] + [call(g,0) for g in range(p)] + [
        clock(j,1-sign) for j, (sign, _) in enumerate(checks)
    ] + [call(g,1) for g in range(p)]
    before, after = {}, {}
    for j, (sign, (x,y,z)) in enumerate(checks):
        a, b = p+2*j, p+2*j+1
        seq[x].append(call(a,0))
        seq[y].append(call(a,1))
        seq[a].append(call(b,0))
        seq[z].append(call(b,1))
        seq[b].append(clock(j,sign))
        for g in (a,b):
            after[call(g,2)] = [mark(g,i,sign) for i in range(2)]
            for i in range(2):
                if sign:
                    before[call(g,i)] = [mark(g,i,0)]
                else:
                    after[call(g,i)] = [mark(g,i,1)]
    wire = [None]*l
    for sub in [root]+seq:
        for a, b in zip(sub,sub[1:]+sub[:1]):
            chain = [a]+after.get(a,[])+before.get(b,[])+[b]
            for x,y in zip(chain,chain[1:]):
                require(wire[x] is None,"起点冲突")
                wire[x] = y
    require(set(wire)==set(range(l)),"终点冲突")
    return p,h,t,wire

def bit_column(i,t):
    """第 k 个模式的第 i 位，按从低到高的模式编号排列。"""
    step = 1<<i
    col = ((1<<step)-1)<<step
    for j in range(i+1,t):
        col |= col << (1<<j)
    return col


def evaluate(v, rows):
    p,h,t,wire = generate(v,rows)
    l = len(wire)
    full = (1<<(1<<t))-1
    columns = [bit_column(i,t) for i in range(t)]
    transitions = []
    for g in range(t):
        a,b,c = 3*g+1,3*g+2,3*g+3
        transitions.extend([(a,wire[c],wire[a],columns[g]),
                            (b,wire[b],wire[c],columns[g]),
                            (c,wire[a],wire[b],columns[g])])
    clocks = [(3*t+1+2*k,k>=h) for k in range(5*h)]
    # 首次从根走出。状态值为当前到达对应端口的全部模式集合。
    current = [0]*l
    current[wire[0]] = full
    seen = [0]*l
    bad = [0,0]
    for _ in range(1,l):
        require(not current[0],"提前返回")
        nxt = [0]*l
        for i,priority in clocks:
            if current[i+1]:
                bad[priority] |= current[i+1] & ~seen[i]
            nxt[wire[i]] = current[i]
            nxt[wire[i+1]] = current[i+1]
        for i,zero,one,choice in transitions:
            if current[i]:
                right = current[i] & choice
                nxt[one] |= right
                nxt[zero] |= current[i] ^ right
        for i,group in enumerate(current):
            if group:
                require(not (seen[i]&group),"重复访问端口")
                seen[i] |= group
        current = nxt
    require(current[0]==full and all(x==full for x in seen[1:]),"未完整覆盖")
    # 不管原子句是否满足，每组枢轴必须有仅一组选择模式符合新增时序。
    selected = full ^ bad[1]
    complete = set()
    valid = set()
    while selected:
        low = selected & -selected
        code = low.bit_length()-1
        pivot = code & ((1<<p)-1)
        require(pivot not in complete,"固定枢轴时选择顺序不唯一")
        complete.add(pivot)
        if not (bad[0]&low):
            valid.add(pivot)
        selected ^= low
    require(len(complete)==1<<p,"有枢轴无法同时通过新增时序")
    require(1 in valid,"保底模式无解")
    expected = set()
    for x in product((0,1),repeat=v):
        if all(any(x[a//2]==a%2 for a in row) for row in rows):
            expected.add(sum(1<<(2*i+2-b) for i,b in enumerate(x)))
    require(expected=={k for k in valid if not k&1},"严格模式集合与原满足赋值不符")
    return dict(formulas=1,modes=1<<t,pivots=len(complete),accepted=len(expected))

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--log",type=Path,help="写入统计表")
    args = ap.parse_args()
    out = []
    for v,m in [(0,0),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1)]:
        tally = dict(formulas=0,modes=0,pivots=0,accepted=0)
        for rows in product(product(range(2*v),repeat=3),repeat=m):
            entry = evaluate(v,rows)
            for k,n in entry.items():
                tally[k] += n
        out.append(dict(v=v,m=m,**tally))
    total = {k:sum(entry[k] for entry in out) for k in tally}
    report = json.dumps(dict(groups=out,total=total),ensure_ascii=False,indent=2)
    print(report)
    if args.log:
        args.log.write_text(report+"\n",encoding="utf-8")


if __name__ == "__main__":
    main()
