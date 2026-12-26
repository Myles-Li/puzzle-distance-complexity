#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""从 Lean 4.8.0 源码复核候选数字块的构造、各轴上的移动费用、模式数据库与搜索下界。"""
from __future__ import annotations
import verify_upper as verifier
from verify_minimal import extra_export


def prepare() -> None:
    verifier.DEFAULT_ROOTS = ["PayerSearch", "PayerWildcard", "PayerOverlay", "PayerFinal", "PayerCutResult", "PayerBoundary", "PayerSignedResult", "PayerSignedTight", "PayerClaims"]
    verifier.MODULES += (verifier.ROOT,)
    verifier.SELECT = {"Projection": verifier.ROOT / "models" / "Projection.lean"}
    verifier.EXTRA["GeoGate"] = ("Geo.Gate", "Geo.Gate.motion")
    verifier.EXTRA["GeoLocal"] = ("Geo.LocalGate", "Geo.LocalGate.motion", "Geo.Gate.localize")
    for path in verifier.gather(verifier.DEFAULT_ROOTS):
        if b"#print axioms" not in path.read_bytes() and path.stem not in verifier.EXTRA:
            verifier.EXTRA[path.stem] = (extra_export(path),)


if __name__ == "__main__":
    prepare()
    verifier.main()
