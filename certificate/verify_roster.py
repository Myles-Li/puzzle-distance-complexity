#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""从源码复核论文正文及附录的证明，包括单块模式数量的下界和相应的构造。"""
from __future__ import annotations
import verify_payer_search as core
import verify_upper as verifier


def prepare() -> None:
    core.prepare()
    verifier.DEFAULT_ROOTS.append("RosterResult")


if __name__ == "__main__":
    prepare()
    verifier.main()
