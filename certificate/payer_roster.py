#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""从数字华容道的标准目标局面出发，对指定行逐一做循环移位，再核对允许负费用时的表值及每个单块模式的投影路径。"""
from __future__ import annotations
import argparse
import json
from pathlib import Path
from payer_signed import shortest

PATCH = "UULDRDLUURDLDRUULDRD"


def move(n, blank, command):
    j = blank + {"U": -n, "D": n, "L": -1, "R": 1}[command]
    assert 0 <= j < n*n and abs(j//n-blank//n)+abs(j%n-blank%n) == 1
    return j


def make_board(n, k):
    # 每次处理相邻两行。换列时，空格只在这两行正下方的一行内移动，返回时使沿途的数字块复位。
    a = list(range(n*n))
    blank = n*n-1
    steps = 0
    for r in range(0, k, 2):
        height = n-r-3
        word = "U"*height + (PATCH+"L")*(n-2) + PATCH + "R"*(n-2) + "D"*height
        for direction in word:
            j = move(n, blank, direction)
            a[blank], a[j] = a[j], a[blank]
            blank = j
        steps += len(word)
        assert blank == n*n-1
    pos = [None]*(n*n)
    for cell, i in enumerate(a):
        pos[i] = cell
        r, c = divmod(i,n)
        assert divmod(cell,n)==(r,(c+int(r<k))%n)
    m = sum(abs(pos[i]//n-i//n)+abs(pos[i]%n-i%n) for i in range(n*n-1))
    assert m == 2*k*(n-1)
    return pos, steps, m


def path(n, i, p):
    # 空格从受跟踪数字块的下方进入和离开。该数字块每水平移动一格，空格恰好绕行五步。
    if p == i:
        return [], 0
    r, c = divmod(p,n)
    dest = i % n
    up = n-r-2
    word = ("U"*up + "L"*(n-c-1) + ("RULDR" if c < dest else "LURDL")*abs(c-dest)
            + "R"*(n-dest-1) + "D"*up)
    blank = n*n-1
    tags = []
    for command in word:
        j = move(n, blank, command)
        # 费用取决于数字块的移动方向。0 表示水平移动，1 表示竖直移动。
        tags.append((j==p, int(abs(j-blank)==n), 1 if j<blank else -1))
        if j == p:
            p = blank
        blank = j
    assert p == i and blank == n*n-1
    assert sum(own for own, _, _ in tags) == abs(dest-c)
    assert all(d==0 and (s>0)==(dest>c) for own,d,s in tags if own)
    others = len(tags)-abs(dest-c)
    assert others <= 8*n
    return tags,others


def distances(n, k, i, p):
    # 以数字块和空格的位置为状态，反向遍历整个投影图。Bellman–Ford 使用原费用，Dijkstra 使用扣除空格列坐标变化量后的费用。
    root = (n*n-1,i)
    order, indices, arcs = [root], {root:0}, []
    for blank, tile in order:
        outgoing = []
        for delta in (1,-1,n,-n):
            b = blank+delta
            if not (0 <= b < n*n and abs(b//n-blank//n)+abs(b%n-blank%n) == 1):
                continue
            own = b == tile
            old = (b,blank if own else tile)
            if old not in indices:
                indices[old] = len(order)
                order.append(old)
            tag = own, int(abs(delta)==n), (1 if delta>0 else -1)
            outgoing.append((indices[old],tag))
        arcs.append(outgoing)
    assert len(indices) == n*n*(n*n-1)
    prices = {(own,d,s):1 if d else 2*k*int(own and s==1)-s
              for own in (False,True) for d in (0,1) for s in (-1,1)}
    reduced = {(own,d,s):cost+s*(1-d) for (own,d,s),cost in prices.items()}
    raw = shortest(arcs,prices,True)
    pos = shortest(arcs,reduced,False)
    for j,(blank,_) in enumerate(order):
        assert raw[j] == pos[j]+(n-1-blank%n)
    return raw[indices[(n*n-1,p)]], len(indices)


def trial(n):
    k = 2*((n-1)//2)
    pos, steps, m = make_board(n,k)
    ends = {r*n+n-1 for r in range(k)}
    anonymous_max = witness_sum = exact_sum = states = 0
    for i,p in enumerate(pos[:-1]):
        tags, size = path(n,i,p)
        anonymous_max = max(anonymous_max,size)
        if i in ends:
            amount = sum(1 if d else 2*k*int(own and s==1)-s for own,d,s in tags)
            witness_sum += amount
            assert amount >= 2*k*(n-1)+1
            if n <= 8:
                value,count = distances(n,k,i,p)
                states += count
                assert 2*k*(n-1)+1 <= value <= amount
                exact_sum += value
    # 对每个数字块，每个方向的费用之和都不超过 k。集合外的数字块向右移动时总费用为 -k。两类数字块各取一个代表即可。
    for i in (0, n-1):
        for d in (0,1):
            for s in (-1,1):
                price = sum(1 if d else 2*k*int(i==j and s==1)-s for j in ends)
                assert price == (k if d or i in ends else -k*s)
    result = dict(n=n,patterns=k,walk=steps,manhattan=m,checked_projections=n*n-1,
                  max_anonymous=anonymous_max,signed_witness_scaled=witness_sum,
                  signed_floor=m+1,new_pattern_floor=max(0,n*n-35*n+3))
    if states:
        result.update(states=states,signed_exact_scaled=exact_sum)
        assert exact_sum >= k*(m+1)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report",type=Path, help="将本次计算结果保存为 JSON 文件")
    parser.add_argument("--check",type=Path, help="将本次计算结果与指定的 JSON 文件逐项对照")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("请启用 Python 的默认断言检查，运行时不要使用 -O 或 -OO 选项。")
    rows = []
    for n in (3,4,5,6,7,8,17,35,36,64,128):
        rows.append(trial(n))
        print(rows[-1],flush=True)
    if args.report:
        args.report.write_text(json.dumps(rows,indent=2)+"\n",encoding="utf-8")
    if args.check:
        assert json.loads(args.check.read_text(encoding="utf-8"))==rows


if __name__=="__main__":
    main()
