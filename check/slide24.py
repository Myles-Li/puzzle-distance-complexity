# SPDX-License-Identifier: MIT
"""复核一道 24p。统计估计总步数严格小于 65 的走法和局面。"""
from __future__ import annotations
from collections import defaultdict
from heapq import heappop, heappush
import argparse
import json

SIDE = 5
TARGET = bytes(range(1,25)) + b"\0"
START = bytes([13,9,10,11,8, 3,18,22,5,4, 2,0,21,19,14,
               7,1,6,15,20, 17,12,16,23,24])
FORWARD = "UULDRDLLLULDRUULURDLUURRDDDDLULUUURDRRRULLLDRDDLULUURDRRRULLDDDLU"
# 字母表示空格的移动方向。给读者的解法从初始排列出发，最后按行排好数字。
SOLUTION = FORWARD[::-1].translate(str.maketrans('UDLR','DURL'))
RECT = frozenset([13,14,18,19])
MOVES = (('U',-5),('D',5),('L',-1),('R',1))


def insist(p, why):
    if not p:
        raise ValueError(why)


def d(i,j):
    return abs(i//5-j//5) + abs(i%5-j%5)


def md(x):
    return sum(d(i,j-1) for i,j in enumerate(x) if j)


def edges(x):
    a=x.index(0)
    for direction,dx in MOVES:
        b=a+dx
        if b in range(25) and d(a,b)==1:
            y=bytearray(x)
            y[a],y[b]=y[b],0
            yield direction, bytes(y), d(a,x[b]-1)-d(b,x[b]-1)


def proof():
    board=START
    insist(sorted(board)==list(range(25)), '编号不全')
    insist(board.index(0) not in RECT, '空格不可位于封闭矩形')
    inside={board[i]-1 for i in RECT}
    insist(inside==RECT and any(board[i]!=i+1 for i in RECT), '矩形有误')
    # 目标出发首次进矩形时，移出的块必比原来离自身的终点远一格。
    for u in set(range(25))-RECT:
        for v in RECT:
            if d(u,v)==1:
                insist(all(d(u,z)==1+d(v,z) for z in RECT), '矩形边界有误')
    lower=md(board)+2
    for i,step in enumerate(SOLUTION,1):
        nb=[y for m,y,_ in edges(board) if m==step]
        insist(len(nb)==1, f'第 {i} 步越界')
        board=nb[0]
    insist(board==TARGET and lower==len(SOLUTION), '上下界不合')
    return lower


def count_downward():
    # 曼哈顿和每步减少一，所以所有到达同一状态的单调前缀长度相等。
    # 因此仅需对本层合并同一状态，权重是其对应的搜索树路径数。
    level={START:1}
    widths,paths=[],[]
    h=md(START)
    while level:
        widths.append(len(level))
        paths.append(sum(level.values()))
        after=defaultdict(int)
        for x,weight in level.items():
            insist(x!=TARGET and md(x)==h,'曼哈顿层错位')
            for _,y,change in edges(x):
                if change<0:
                    after[y]+=weight
        h-=1
        level=after
    return widths,paths


def verify_with_queue(limit):
    # 第二算法不借助下降条件，显式按 g+M 取出优先队列首项。
    # 独立生成一步能到的所有局面，分别从头计算曼哈顿距离之和。
    pq=[(md(START),0,START)]
    best={START:0}
    counts=defaultdict(int)
    while pq:
        key,cost,x=heappop(pq)
        if key>=limit:
            break
        if cost!=best[x]:
            continue
        insist(x!=TARGET, '找到更短解')
        counts[cost]+=1
        r,c=divmod(x.index(0),5)
        for u,v in [(r,c-1),(r,c+1),(r-1,c),(r+1,c)]:
            if min(u,v)<0 or max(u,v)>=5:
                continue
            a,b=5*r+c,5*u+v
            word=list(x)
            word[a],word[b]=word[b],0
            y=bytes(word)
            if y not in best or cost+1<best[y]:
                best[y]=cost+1
                heappush(pq,(cost+1+md(y),cost+1,y))
    return [counts[i] for i in range(max(counts)+1)]


def report(quick=False):
    optimum=proof()
    widths,paths=count_downward()
    if not quick:
        insist(verify_with_queue(optimum)==widths, '独立优先队列的逐层计数有出入')
    return dict(n=SIDE,start=list(START),solution=SOLUTION,md=md(START),optimum=optimum,
                distinct=sum(widths),tree=sum(paths),widths=widths,paths=paths)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--quick',action='store_true',help='省略第二算法的优先队列交叉核验')
    p.add_argument('--json',action='store_true',help='打印逐层计数')
    args=p.parse_args()
    result=report(args.quick)
    if args.json:
        print(json.dumps(result,ensure_ascii=False))
    else:
        print('M =',result['md'],'  D =',result['optimum'])
        print('估计总步数低于最少复原步数时，共有',result['distinct'],'个不同局面，',
              result['tree'],'种走法（含一步未走的情形）。')
        print('局面最多的一层共有',max(result['widths']),'个局面，已走步数为',result['widths'].index(max(result['widths'])))
        print('空格方向',SOLUTION)
