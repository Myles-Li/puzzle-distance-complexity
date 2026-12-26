# SPDX-License-Identifier: MIT
"""复核 formal/Five.lean 中的一道 24p。全程可以少走两步，每个短于全程的连续片段都已最短。只搜索各端点八步以内能到的局面。"""
from collections import deque
from functools import lru_cache
import json
from pathlib import Path

goal = bytes([*range(1,25),0])


def check(test):
    if not test:
        raise ValueError("给定的局面与独立核验的最少步数不符")


def choices(src):
    p = src.index(0)
    for op,d in zip('UDLR',(-5,5,-1,1)):
        q=p+d
        if 0<=q<25 and abs(q%5-p%5)+abs(q//5-p//5)==1:
            x=bytearray(src)
            x[p],x[q]=x[q],x[p]
            yield op,bytes(x)


def trace(start,word):
    states=[start]
    for key in word:
        states.append(dict(choices(states[-1]))[key])
    check(states[-1]==goal)
    return states


@lru_cache(None)
def region(start,bound):
    check(0<=bound<=8)
    seen={start:0}
    q=deque([start])
    while q:
        u=q.popleft()
        k=seen[u]
        if k==bound:
            continue
        for _,v in choices(u):
            if v not in seen:
                seen[v]=k+1
                q.append(v)
    return seen


def exact(x,y,d):
    # d 步内的每条候选路都穿过两球交集，检查交点两侧最短路之和。
    a,b=region(x,d//2),region(y,d-d//2)
    check(min(a[k]+b[k] for k in a.keys() & b.keys())==d)


def main():
    path=Path(__file__).with_name('proper.json')
    item=json.loads(path.read_text(encoding='utf-8-sig'))
    start=bytes(item['board'])
    check(sorted(start)==list(range(25)))
    short=trace(start,item['optimal'])
    long=trace(start,item['reference'])
    check(len(short)==15 and len(long)==17 and item['k']==14)
    exact(start,goal,14)
    count=0
    for i in range(16):
        for j in range(i+1,17):
            if (i,j)!=(0,16):
                exact(long[i],long[j],j-i)
                count+=1
    check(count==135)
    print('5x5',item['optimal'],item['reference'])
    print('Optimal 14, supplied 16. Verified 135 nonempty proper segments.')


if __name__=='__main__':
    main()
