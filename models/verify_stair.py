# SPDX-License-Identifier: MIT
"""从独立临时目录冷编曼哈顿精确超额和按边长设置阈值的 Lean 证明。"""
from pathlib import Path
import sys

import verify_tiles as main

main.SOURCE_DIRS += (main.ROOT/"loop",)
# 使用停车模型的局面投影。另一个 Projection 属于独立的归约。
main.PREFERRED_SOURCES = {"Projection": main.HERE/"Projection.lean"}
main.LAST = ("StairBackup", "StairDP", "SnakeCompile")
main.EXPECTED = {
    "MDStair.combined", "MDStair.Ring.supplied", "MDFlow.Input.Batch.result",
    "MDFlow.Input.Batch.supplied_ok", "MDFlow.Input.Pair.fixed",
    "MDStair.Window.charge", "MDStair.Snake.account", "MDStair.Snake.finish",
    "MDStair.Snake.make", "MDFlow.Input.Area.compile", "MDFlow.Input.Area.arbitrary",
    "MDFlow.Input.Area.slope"
}

if __name__ == "__main__":
    if "--output" not in sys.argv:
        sys.argv.extend(["--output", str(Path(__file__).with_name("stair-clean.log"))])
    main.main()

