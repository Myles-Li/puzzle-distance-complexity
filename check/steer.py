# SPDX-License-Identifier: MIT
"""独立核对修复算法。小规模例子只测试如何选择新的排列，避开仅对大规模情形适用的参数。"""
from collections import Counter, deque
from functools import lru_cache
from itertools import permutations
from math import comb, factorial
from random import Random


def require(ok):
    if not ok:
        raise AssertionError("条件计数或输出局面核对失败")


def reachable(n):
    # 按目标位置给数字块编号，最大编号表示空格。广度优先搜索仅用于二阶。
    home = tuple(range(n*n))
    found = {home}
    todo = deque([home])
    while todo:
        a = todo.popleft()
        p = a.index(n*n-1)
        for j in (p-n,p+n,p-1,p+1):
            if 0 <= j < n*n and abs(p%n-j%n)+abs(p//n-j//n)==1:
                b = swap(a,p,j)
                if b not in found:
                    found.add(b)
                    todo.append(b)
    return found


def swap(a,i,j):
    v = list(a)
    v[i],v[j] = v[j],v[i]
    return tuple(v)


def legal(a,n):
    # 每次滑动交换两项且空格换色。按整排列逆序数与空格颜色检查。
    inv = sum(x>y for i,x in enumerate(a) for y in a[i+1:])
    p = a.index(n*n-1)
    return (inv+p//n+p%n)%2==0


def fail(test,number):
    _,_,low,t = test
    return int(number<t if low else number>t)


def hits(test,a,r):
    x,y,_,_ = test
    return sum(j in x and a[j] in y for j in range(r,len(a)))


@lru_cache(None)
def dp(test,r,b,c):
    # r 个未放格，b 块目标标签，c 对已命中。边界系数为零时不计算子项。
    if not r:
        return fail(test,c)
    v = int(r-1 in test[0])
    good = b*dp(test,r-1,b-1,c+v) if b else 0
    other = (r-b)*dp(test,r-1,b,c) if b<r else 0
    return good+other


def conditional(test,a,r):
    b = sum(v in test[1] for v in a[:r])
    c = hits(test,a,r)
    value = dp(test,r,b,c)
    # 用超几何计数独立比对。先选出 b 个满足条件的数字块的位置，再把两组数字块分别排序。
    u = sum(j<r for j in test[0])
    direct = sum(comb(u,j)*comb(r-u,b-j)*fail(test,c+j) for j in range(min(u,b)+1))
    require(value==direct*factorial(b)*factorial(r-b))
    return value


def complete(a,r):
    return (p+a[r:] for p in permutations(a[:r]))


def fault(a,n,tests):
    return int(not legal(a,n))+sum(fail(w,hits(w,a,0)) for w in tests)


def loss(a,n,tests,r):
    parity = factorial(r)//2 if r>=3 else sum(not legal(x,n) for x in complete(a,r))
    return parity+sum(conditional(w,a,r) for w in tests)


def score(a,n,tests,r):
    return max(factorial(r)-loss(a,n,tests,r),0)


def steer(x,n,tests,z):
    a = b = tuple(range(n*n))
    change = 0
    value = score(b,n,tests,n*n)
    require(4*value>=factorial(n*n))
    for r in reversed(range(n*n)):
        i = a.index(x[r])
        require(i<=r)
        entries = [score(swap(b,r,j),n,tests,r) for j in range(r+1)]
        peak = max(entries)
        require(0<value<=sum(entries))
        adjust = (z+1)*entries[i]<z*peak
        j = entries.index(peak) if adjust else i
        change += int(adjust)
        a,b = swap(a,r,i),swap(b,r,j)
        value = entries[j]
        require(value>0 and sum(p!=q for p,q in zip(a,b))<=3*change)
    require(a==x and value==1 and not fault(b,n,tests))
    return change,b


def examples(n):
    upper = (frozenset((0,1)),frozenset((0,1)),False,1)
    if n==2:
        return (upper,)
    # 前两个矩形失败事件重叠，故截断前可出现负分数。
    return (upper,(frozenset((2,3)),frozenset((2,3)),False,1),
            (frozenset((0,1,2)),frozenset(range(3,n*n)),True,1))


def tiny():
    n = 2
    tests = examples(n)
    all_boards = list(permutations(range(4)))
    require({a for a in all_boards if legal(a,n)}==reachable(n))
    for a in all_boards:
        for r in range(5):
            require(loss(a,n,tests,r)==sum(fault(x,n,tests) for x in complete(a,r)))
    for z in (1,2,3,8):
        hist = Counter(steer(x,n,tests,z)[0] for x in all_boards)
        moment = sum(k*(z+1)**j*z**(4-j) for j,k in hist.items())
        require(z**4*moment<=4*factorial(4)*(z*z+1)**4)
        print('2x2', 'z',z, 'histogram', sorted(hist.items()))


def larger(n,seed):
    rng = Random(seed)
    tests = examples(n)
    size = n*n
    home = tuple(range(size))
    require(fault(home,n,tests)>=2)
    checked = 0
    for r in range(8):
        for _ in range(4):
            a = tuple(rng.sample(home,size))
            require(loss(a,n,tests,r)==sum(fault(x,n,tests) for x in complete(a,r)))
            checked += factorial(r)
    hist = Counter()
    for _ in range(20):
        x = tuple(rng.sample(home,size))
        for z in (1,2,8):
            k,_ = steer(x,n,tests,z)
            hist[k] += 1
    print(f'{n}x{n}', 'local completions',checked, 'repairs', sorted(hist.items()))


if __name__=='__main__':
    tiny()
    larger(3,2307)
    larger(5,2405)
    print('PASS')

