# SPDX-License-Identifier: MIT
"""只在新临时目录复编曼哈顿论文的 Lean 依赖图，记录每份源文件的指纹和公理。"""
from pathlib import Path
import re
import hashlib
import sys

import verify_stair as stair

# 复用旧的依赖解析、源码 SHA-256、编译器退出码与公理检查。
# 相关目录包含两个作用不同的 Projection，由 verify_stair 明确选择停车版。
main = stair.main
main.LAST = ("ExcessChecks",)
manifest = Path(__file__).with_name("ExcessChecks.lean").read_text(encoding="utf-8-sig")
main.EXPECTED.update(re.findall(r"^#print axioms ([\w.]+)$", manifest, flags=re.M))

def inventory():
    """只解析源文件。此项不运行 Lean，也不能单独证明任何定理。"""
    graph = main.sources()
    forbidden = re.compile(r"\b(sorryAx|sorry|axiom|admit|unsafe|native_decide)\b")
    for name, (src, _, raw) in graph.items():
        for i, line in enumerate(raw.decode("utf-8-sig").splitlines(), 1):
            if forbidden.search(line.partition("--")[0]):
                raise RuntimeError(("需复核的声明", name, i, line.strip()))
        print(f"{hashlib.sha256(raw).hexdigest()}  {src.as_posix()}")
    print(f"仅源文件清点，共 {len(graph)} 个模块，冷编将要求 {len(main.EXPECTED)} 个声明的公理清单。")


if __name__ == "__main__":
    if sys.argv[1:] == ["--sources"]:
        inventory()
        raise SystemExit(0)
    if "--output" not in sys.argv:
        sys.argv.extend(["--output", str(Path(__file__).with_name("excess-clean.log"))])
    main.main()
