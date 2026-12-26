-- SPDX-License-Identifier: MIT
import GeoRibbon
import GeoResult
/-!
任意 n≥512 的标准行序目标滑块盘。在估价可以任意精确的情形下，
仍存在对所有平局顺序都成立的指数多个不同的必经搜索状态。
-/
open Parking OptimalSearch Belt.Reversed
namespace Geo
variable {n q : Nat}

theorem every_size (big : 512≤n) :
    let q := n/256
    let N := Belt.fact q ^ q
    0<N ∧ 2^(inputBits n)≤N^6193152 ∧
    (∀ w, 2^w≤2*(n*n) → 2^(w*(n*n))≤N^6193152) ∧
    ∃ S : Normal n, Hard n N S :=
  complete big (routes (by omega) (by omega))

theorem arbitrarily_close (two : 2≤q) (fit : 256*q≤n) :
    ∃ S : Normal n, Cloud n (Belt.fact q ^ q) S ∧
      ∀ L, 0<L → Examples n (Belt.fact q ^ q) S L :=
  arbitrary_precision two fit (routes two fit)

theorem forced (two : 2≤q) (fit : 256*q≤n) :
    ∃ S : Normal n, Cloud n (Belt.fact q ^ q) S ∧
    ∀ L, 0<L → ∀ H : Normal n → Nat,
      Admissible (RealEdge n) H L (rowGoal n) →
      (∀ x g h, Walk (RealEdge n) S g x → Walk (RealEdge n) x h (rowGoal n) →
        g+h=score n S → 0<h → H x<L*h) →
      ∀ next, Enumerates (RealEdge n) next → ∀ prune,
        EveryRun (RealEdge n) next H L S (rowGoal n) prune (Belt.fact q ^ q) ∧
        ∀ d, Exact (RealEdge n) S (rowGoal n) d →
          VerifyRuns next H L S (rowGoal n) d prune (Belt.fact q ^ q) :=
  actual two fit (routes two fit)

#print axioms every_size
#print axioms arbitrarily_close
#print axioms forced
end Geo
