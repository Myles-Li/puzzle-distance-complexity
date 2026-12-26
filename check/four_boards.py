# SPDX-License-Identifier: MIT
"""两张编号表的有限实例。只检查指定的例子，全部计数定理另由 Lean 验证。"""
from collections import deque
from itertools import product
from pathlib import Path
import json

GOAL='123456780'
LEFT='152746380'
RIGHT='362148750'
DISTANCES={'152746380':12,'352146780':12,'162748350':14,'362148750':12}


def need(value):
    if not value:
        raise ValueError('例子与独立结果不符')


def neighbors(s):
    i=s.index('0')
    r,c=divmod(i,3)
    for j in (i-3,i+3,i-1,i+1):
        if 0<=j<9 and abs(j//3-r)+abs(j%3-c)==1:
            a=list(s)
            a[i],a[j]=a[j],a[i]
            yield ''.join(a)


def four():
    # 逐格选择，事后过滤编号恰用一次的完整排列。
    tables={''.join(x) for x in product(*[set(z) for z in zip(LEFT,RIGHT)])
            if sorted(x)==sorted(GOAL)}
    need(tables==set(DISTANCES))
    lengths={GOAL:0}
    queue=deque([GOAL])
    while queue:
        s=queue.popleft()
        if lengths[s]<14:
            for y in neighbors(s):
                if y not in lengths:
                    lengths[y]=lengths[s]+1
                    queue.append(y)
    found={x:lengths[x] for x in tables}
    need(found==DISTANCES)
    print('3x3',sorted(found.items()),'BFS',len(lengths))


def ending():
    d=json.loads(Path(__file__).with_name('slide24.json').read_text(encoding='utf-8-sig'))
    b=d['start'].copy()
    home=list(range(1,25))+[0]
    score=lambda:sum(abs(i//5-(v-1)//5)+abs(i%5-(v-1)%5) for i,v in enumerate(b) if v)
    scores=[score()]
    for i,c in enumerate(d['solution'],1):
        p=b.index(0)
        q=p+dict(U=-5,D=5,L=-1,R=1)[c]
        need(0<=q<25 and abs(q//5-p//5)+abs(q%5-p%5)==1)
        b[p],b[q]=b[q],b[p]
        if i==59:
            expect=home.copy()
            expect[13],expect[14],expect[18]=19,14,15
            need(b==expect)
        scores.append(score())
    need(b==home)
    need(scores==list(range(63,3,-1))+list(range(5,-1,-1)))
    need(d['solution'][-6:]=='ULURDD')
    print('5x5',[(i,scores[i],i+scores[i]) for i in (0,20,59,60,65)])


if __name__=='__main__':
    four()
    ending()

