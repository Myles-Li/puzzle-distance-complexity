-- SPDX-License-Identifier: MIT
-- 无附加假设的滑块最短解尾界。复用原有 12/5 上界中的均值部分，取新的整数指数。
import AvgSharp
import sparse.CrossMain
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

open Ticket.Fold.Unit

theorem fold_tail (n : Nat) (hn : 5≤n) :
    (∃ M B, Roster (Regular n) M B) ∧
    ∃ u d, u^20≤n ∧ n<(u+1)^20 ∧
      d^5≤C^5*(n^12*(n.log2+2)^25) ∧
      n.log2+1≤20*logWidth (u+1) ∧
      ∀ M B, Roster (Regular n) M B →
        0<readers n M B ∧
        2^((u+1)^16*(logWidth (u+1))^10) * weighted n M B (fun A =>
          if rawMD n A + cap n d (u+1) 28 ((logWidth (u+1))^5)<opt n A then 1 else 0)
          ≤ 8*readers n M B := by
  obtain ⟨ex,u,d,F,lo,hi,ord,_,finish⟩ := Ticket.Fold.Unit.main n hn
  have pos := Nat.zero_lt_succ u
  have bound := Nat.le_of_lt hi
  refine ⟨ex,u,d,lo,hi,ord,log_both (by omega) pos bound (by decide),?_⟩
  intro M B r
  obtain ⟨many,_,_,x,y,_⟩ := finish _ _ r
  exact ⟨many,sharp hn r (Nat.le_trans x y) pos bound⟩

end BoardSpread
#print axioms BoardSpread.fold_tail
