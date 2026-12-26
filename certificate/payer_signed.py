#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""遍历三阶数字华容道的全部可解局面和相应的投影图，核对允许负费用时的转换公式。仅使用 Python 标准库。"""
from __future__ import annotations

from collections import deque
from heapq import heappop, heappush
import argparse
import json
from pathlib import Path
from random import Random

N, BLANK, STAR = 3, 8, -1
CELLS = tuple(range(BLANK+1))
TILES = tuple(range(BLANK))
SLOTS = tuple((i,d,s) for i in TILES for d in (0,1) for s in (-1,1))
NEIGHBORS = tuple(tuple(j for j in CELLS
                        if abs(i//N-j//N)+abs(i%N-j%N)==1) for i in CELLS)
PATTERNS = ((0,1), (1,2), (0,2), (0,3,4), (), (2,5), (5,6,7))


def reverse_graph(pattern):
    # 状态依次记录空格和受跟踪数字块的位置。反向搜索时仍按正向移动的数字块及其移动方向计算费用。
    root = (BLANK,*pattern)
    index = {root: 0}
    order = [root]
    edges = []
    for node in order:
        blank = node[0]
        outgoing = []
        for other in NEIGHBORS[blank]:
            label = STAR
            old = list(node)
            old[0] = other
            if other in node[1:]:
                k = node.index(other)
                label = pattern[k-1]
                old[k] = blank
            pos = tuple(old)
            if pos not in index:
                index[pos] = len(order)
                order.append(pos)
            tag = label, int(abs(blank-other)==N), (1 if other>blank else -1)
            outgoing.append((index[pos],tag))
        edges.append(outgoing)
    return index,edges


def shortest(edges, prices, signed):
    # 对含负权边的原图用 Bellman–Ford 算法求最短路径，对转换后的非负权图独立运行 Dijkstra 算法。
    big = 10**15
    distance = [big]*len(edges)
    distance[0] = 0
    if signed:
        for _ in range(len(edges)):
            changed = False
            for i,outgoing in enumerate(edges):
                if distance[i] == big:
                    continue
                for j,tag in outgoing:
                    cost = distance[i]+prices[tag]
                    if cost < distance[j]:
                        distance[j] = cost
                        changed = True
            if not changed:
                break
        else:
            raise ValueError("投影图中存在可达的负费用环路")
    else:
        assert min(prices.values()) >= 0
        heap = [(0,0)]
        while heap:
            cost,i = heappop(heap)
            if cost != distance[i]:
                continue
            for j,tag in edges[i]:
                new = cost + prices[tag]
                if new < distance[j]:
                    distance[j] = new
                    heappush(heap, (new,j))
    assert max(distance)<big
    assert all(distance[j] <= distance[i]+prices[tag]
               for i,row in enumerate(edges) for j,tag in row)
    return distance


def prepare():
    # 分别抽取往返总费用和正向费用，二者之差给出反向费用。往返总费用非负，单次移动的费用可以为负。
    rng = Random(20261226)
    original,fees = [],{a:0 for a in SLOTS}
    for pattern in PATTERNS:
        raw = {}
        for i in (*pattern,STAR):
            for d in (0,1):
                total,bias = rng.randrange(8),rng.randrange(-6,7)
                raw[i,d,1] = bias
                raw[i,d,-1] = total-bias
        for i,d,s in SLOTS:
            fees[i,d,s] += raw[i if i in pattern else STAR,d,s]
        original.append((pattern,raw))
    cap = max(fees.values())+1
    extra = []
    for i in TILES:
        # 为每个数字块新增一张单块模式表，用满各方向的剩余预算。未跟踪数字块的移动费用为零。
        fill = {(j,d,s):(0 if j==STAR else cap-fees[i,d,s]) for j in (STAR,i)
                for d in (0,1) for s in (-1,1)}
        extra.append(((i,),fill))
    all_orders = original+extra
    for i,d,s in SLOTS:
        assert sum(costs[i if i in p else STAR,d,s] for p,costs in all_orders)==cap
    return cap,all_orders


def run():
    cap,orders = prepare()
    tables = []
    rejected = 0
    raw_negative = 0
    signed_negative = 0
    for k,(pattern,prices) in enumerate(orders):
        index,edges = reverse_graph(pattern)
        raw = shortest(edges,prices,True)
        raw_negative += sum(v<0 for v in prices.values())
        signed_negative += sum(v<0 for v in raw)
        # 平均费用统一乘二。即使正反方向的费用之和为奇数，也能用整数精确计算。
        mean = {(i,d,s):cost+prices[i,d,-s] for (i,d,s),cost in prices.items()}
        axis = shortest(edges,mean,False)
        if k < len(PATTERNS):
            broken = prices.copy()
            broken[STAR,1,1] = -1-broken[STAR,1,-1]
            try:
                shortest(edges[:],broken,True)
            except ValueError:
                rejected += 1
            else:
                raise AssertionError("未能检出已知可达的负费用环路")
        tables.append((pattern,index,raw,axis))
    assert raw_negative>0 and signed_negative>0 and rejected==len(PATTERNS)

    # 用各数字块和空格的位置组成的元组表示局面。从标准目标局面出发，在每个可解局面上比较两组表的估计值。
    frontier = deque([(CELLS,0)])
    seen = {CELLS}
    gap_min = 10**15
    gap_max = dominant = diameter = 0
    while frontier:
        state,d = frontier.popleft()
        diameter = max(diameter,d)
        blank = state[BLANK]
        before = filled = after = 0
        for k,(pattern,index,raw,axis) in enumerate(tables):
            ident = index[(blank,*(state[i] for i in pattern))]
            if k<len(PATTERNS):
                before += raw[ident]
            filled += raw[ident]
            after += axis[ident]
        assert 2*before<=after==2*filled<=2*cap*d
        gap_min = min(gap_min,filled-before)
        gap_max = max(gap_max,filled-before)
        dominant += filled>before
        for adjacent in NEIGHBORS[blank]:
            pos = list(state)
            pos[pos.index(adjacent)] = blank
            pos[BLANK] = adjacent
            key = tuple(pos)
            if key not in seen:
                seen.add(key)
                frontier.append((key,d+1))
    assert len(seen)==181440 and diameter==31
    return dict(n=N,scale=cap,patterns=len(PATTERNS),added_singletons=len(TILES),
                abstract_states=sum(len(index) for _,index,_,_ in tables),
                negative_prices=raw_negative,negative_entries=signed_negative,rejected_negative_cycles=rejected,
                solvable=len(seen),diameter=diameter,dominates_strictly=dominant,
                min_gain=gap_min,max_gain=gap_max,tight_equal=len(seen))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--report", type=Path, help="将本次计算结果保存为 JSON 文件")
    ap.add_argument("--check", type=Path, help="将本次计算结果与指定的 JSON 文件逐项对照")
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("请启用 Python 的默认断言检查，运行时不要使用 -O 或 -OO 选项。")
    result = run()
    print(result)
    if args.report:
        args.report.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    if args.check:
        assert json.loads(args.check.read_text(encoding="utf-8"))==result


if __name__=="__main__":
    main()
