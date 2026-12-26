# SPDX-License-Identifier: MIT
"""用 Python 3.11 标准库复核两组覆盖界的算术，不计算精确覆盖数。"""

from collections import defaultdict
from math import factorial


def tile_ball() -> int:
    # 按行编号 0 到 24。只允许空格移到上下左右相邻的格子。
    cells = range(25)
    neighbors = [
        [j for j in cells if abs(i // 5 - j // 5) + abs(i % 5 - j % 5) == 1]
        for i in cells
    ]
    largest = 0
    for start in cells:
        # 按空格的上一位置和当前位置汇总路径条数，零步也计一次。
        paths = {(None, start): 1}
        total = 1
        for _ in range(20):
            new = defaultdict(int)
            for (prev, here), number in paths.items():
                for dest in neighbors[here]:
                    if dest != prev:
                        new[here, dest] += number
            paths = new
            total += sum(paths.values())
        largest = max(largest, total)
    return largest


def loop_ball() -> int:
    # 同一段只动行或只动列。每条线的净位移为 0、±1 或 ±2。
    # 五条线独立选择，按步数取 (1 + 2x + 2x²)^5 − 1 的系数。
    segment = [1]
    for _ in range(5):
        product = [0] * (len(segment) + 2)
        for i, number in enumerate(segment):
            for j, ways in enumerate((1, 2, 2)):
                product[i + j] += number * ways
        segment = product
    segment[0] = 0

    # 固定首段方向后，行段与列段交替出现。按首段长度拆分总步数。
    # 非空序列有两种首段方向，空序列只计一次。
    words = [1]
    for t in range(1, 11):
        words.append(sum(segment[k] * words[t - k] for k in range(1, t + 1)))
    return 1 + 2 * sum(words[1:])


def check(game: str, upper: int, expected: tuple[int, int]) -> None:
    # 两种游戏各有 25!/2 个可解局面。整除后向上取整，全程不用浮点数。
    lower = (factorial(25) // 2 + upper - 1) // upper
    if (upper, lower) != expected:
        raise AssertionError(f"{game} 计算不符 / mismatch {(upper, lower)} != {expected}")
    print(f"{game}  每项覆盖上界 / starts per entry ≤ {upper:,}")
    print(f"    不同局面数下界 / distinct entries ≥ {lower:,}")


if __name__ == "__main__":
    check("24p (20 步 / moves)", tile_ball(), (110_135_993, 70_418_441_877_266_164))
    check("Loopover (10 步 / moves)", loop_ball(), (591_542_609_417, 13_110_813_825_076))
    print("算术核对通过。覆盖证明见 Lean。 / Arithmetic verified. See Lean for the proofs.")
    print("TileBall.lean, ShiftBall.lean, CoverCases.lean, CoverSets.lean")
