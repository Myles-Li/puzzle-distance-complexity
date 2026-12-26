# SPDX-License-Identifier: MIT
"""遍历小规模全称串、辅助证书和全部公式真值表，检验两个共同首步承诺。"""
import json
import sys


def audit(m: int, r: int) -> dict:
    lines, proofs = 1 << m, 1 << r
    prefixes = 1 << (2 * m + 1)
    masks = 1 << (lines * proofs)
    tied = 0
    for table in range(masks):
        # 直接按公式两支分别列出可行赋值。不同辅助证书都保留。
        assignments = []
        for v in range(prefixes):
            x = v >> (m + 1)
            y = (v >> 1) & (lines - 1)
            center = x == y and v & 1 == 0
            for a in range(proofs):
                if center and (table >> (x * proofs + a)) & 1:
                    assignments.append((v, 0, 0))
                assignments.append((v, 1, int(center)))
        # 单独计算投影，供检查方向、共同性和费用。
        exists = [bool((table >> (y * proofs)) & ((1 << proofs) - 1))
                  for y in range(lines)]
        centers = {(x << (m + 1)) + (x << 1): exists[x] for x in range(lines)}
        firsts = []
        for w in range(prefixes):
            best = 2 * m + 3
            sides, used = set(), set()
            for v, fee, z in assignments:
                amount = (w ^ v).bit_count() + fee
                if amount < best:
                    best, sides, used = amount, {z}, {fee}
                elif amount == best:
                    sides.add(z)
                    used.add(fee)
            assert best == (0 if centers.get(w, False) else 1)
            assert sides == {int(w in centers and not centers[w])}
            if len(used) == 2:
                assert w not in centers and sides == {0}
                tied += 1
            firsts.append(sides.pop())
        assert 0 in firsts and sum(firsts) == lines - sum(exists)
        assert (len(set(firsts)) == 1) == all(exists)
        # 同一已知距离的独立版本。只有无满足点时所有方向都为零。
        known = {int(bool(b and exists[x])) for b in range(2) for x in range(lines)}
        assert (len(known) == 1) == (not any(exists))
    return {"全称位": m, "证书位": r, "真值表": masks,
            "检查前缀": masks * prefixes, "两支并列": tied}


def audit_flat(q: int) -> dict:
    # truthful 第 i 位为一表示询问 i 不可满足，故该位费用不可免。
    size = 1 << q
    tables = 1 << size
    for truthful in range(size):
        for circuit in range(tables):
            opt = []
            for w in range(2):
                candidates = []
                for v in range(2):
                    for u in range(size):
                        if u & truthful != truthful:
                            continue
                        out = (circuit >> u) & 1
                        candidates.append(((v ^ w) + u.bit_count(), v & (1 - out)))
                least = min(t for t, _ in candidates)
                choices = {z for t, z in candidates if t == least}
                assert least == truthful.bit_count()
                assert len(choices) == 1
                opt.append(choices.pop())
            assert opt[0] == 0
            assert (opt[0] == opt[1]) == bool((circuit >> truthful) & 1)
    return {"询问数": q, "回答向量": size, "后处理表": tables, "核查的成对实例数": size * tables}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("请开启断言。")
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    sizes = [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (3, 0)]
    print(json.dumps({"两距离": [audit(m, r) for m, r in sizes],
                      "一未知距离": [audit_flat(q) for q in range(4)]},
                     ensure_ascii=False, indent=2))
