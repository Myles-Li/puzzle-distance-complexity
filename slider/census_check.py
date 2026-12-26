# SPDX-License-Identifier: MIT
"""独立枚举混合输入，核查根方向计数与副分支抑制。"""
import json
import sys


def verify(m: int, q: int) -> dict:
    row = 2 * (q + 1) + 1
    d, n = m * row, 1 << m
    block = (1 << row) - 1
    codes = [sum(block << ((m - j - 1) * row) for j in range(m) if x >> j & 1)
             for x in range(n)]
    # 枚举所有可能的真实回答。费用位 0 表示存在见证。
    trials = 1 << (q * n)
    for truth in range(trials):
        fees = [(truth >> (q * x)) & ((1 << q) - 1) for x in range(n)]
        data = []
        for x, c in enumerate(codes):
            for u in range(1 << q):
                if u & fees[x] != fees[x]:
                    continue
                data.append((c, u.bit_count(), (x, u)))
                data.extend((c ^ (1 << j), u.bit_count(), None) for j in range(d))
        # 全部最优候选须指向相同的代码与诚实费用，或同为副分支。
        matched = [0] * (1 << n)
        for w in range(1 << d):
            low = d + q + 1
            winners = set()
            for v, fee, item in data:
                val = (w ^ v).bit_count() + fee
                if val < low:
                    low, winners = val, {item}
                elif val == low:
                    winners.add(item)
            if w in codes:
                x = codes.index(w)
                assert winners == {(x, fees[x])}
            else:
                assert winners == {None}
            # 也枚举所有外层判定结果，分别增加固定方向后按分量数计数。
            for accepted in range(1 << n):
                positions = {0 if v is None else (accepted >> v[0]) & 1 for v in winners}
                assert len(positions) == 1
                two_with_zero = len(positions | {0}) == 2
                one_with_one = len(positions | {1}) == 1
                assert two_with_zero == one_with_one
                matched[accepted] += int(two_with_zero)
        assert matched == [t.bit_count() for t in range(1 << n)]
    return {"计数位": m, "询问位": q, "真值表数": trials, "核查的局面数": trials << d}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言。")
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    runs = [(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1)]
    print(json.dumps([verify(m, q) for m, q in runs], ensure_ascii=False, indent=2))
