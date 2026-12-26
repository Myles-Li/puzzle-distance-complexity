#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""从源码复核由一对公式构造极小非最短解的证明，记录各模块的散列值和公理检查结果。"""
from __future__ import annotations
from pathlib import Path
import verify_upper as verifier


def extra_export(path: Path) -> str:
    # 若上游模块未显式检查依赖的公理，则补查文件中最后一个有名称的定理。
    # 若文件只包含定义，则选取最后一个普通定义。名称解析有误时，Lean 会报错。
    stack: list[str] = []
    theorems: list[str] = []
    definitions: list[str] = []
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        words = line.partition("--")[0].split()
        if not words:
            continue
        if words[0] == "namespace":
            stack.append(words[1])
        elif words[0] == "section":
            stack.append("")
        elif words[0] == "end" and stack:
            stack.pop()
        elif words[0] in ("theorem", "def"):
            target = theorems if words[0] == "theorem" else definitions
            target.append(".".join([part for part in stack if part] + [words[1].split("(")[0]]))
    return (theorems or definitions)[-1]


def prepare() -> None:
    verifier.DEFAULT_ROOTS = ["MinimalDP"]
    for path in verifier.gather(verifier.DEFAULT_ROOTS):
        if b"#print axioms" not in path.read_bytes() and path.stem not in verifier.EXTRA:
            verifier.EXTRA[path.stem] = (extra_export(path),)


if __name__ == "__main__":
    prepare()
    verifier.main()
