-- SPDX-License-Identifier: MIT
-- 对全体标准可解盘的三个主要观测量，同时给出任意正整数尺度尾界和方差界。
import AvgVariance
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

def concentration (n M : Nat) (B : Nat → Board) (F : Board → Nat) :=
  (∀ s, 0<s → 2^(s^2)*deviation n M B F (width n s) ≤ 8*readers n M B) ∧
  varianceBill n M B F ≤ (readers n M B*width n 1)^2*(41*readers n M B)

theorem statistics (n : Nat) (hn : 5≤n) :
    (∃ M B, Roster (Regular n) M B) ∧
    ∀ M B, Roster (Regular n) M B →
      0<readers n M B ∧
      concentration n M B (opt n) ∧
      concentration n M B (rawMD n) ∧
      concentration n M B (excess n) := by
  refine ⟨all_permutations n,?_⟩
  intro M B r
  obtain ⟨_,a,_⟩ := good_exists hn 0
  obtain ⟨_,hi,_⟩ := r.covers _ a
  have eq : 2*readers n M B=M := half_all hn r
  have aux (F : Board → Nat) (h : stable n F) : concentration n M B F :=
    ⟨subgaussian hn r h,variance hn r h⟩
  exact ⟨by omega,aux _ (opt_stable hn),aux _ (md_stable n),aux _ (excess_stable hn)⟩
end BoardSpread
#print axioms BoardSpread.statistics
