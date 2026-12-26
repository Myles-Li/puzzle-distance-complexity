-- SPDX-License-Identifier: MIT
-- 无附加假设的滑块最短解尾界。复用原有 42/17 上界中的均值部分，取新的整数指数。
import AvgSharp
import sparse.MeanMain
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

open Ticket.Scale

theorem forty_two (n : Nat) (hn : 5≤n) :
    (∃ M B, Roster (Regular n) M B) ∧
    ∃ u d, u^17≤n ∧ n<(u+1)^17 ∧
      d^17≤C^17*(n^42*(n.log2+2)^34) ∧
      n.log2+1≤17*logWidth (u+1) ∧
      ∀ M B, Roster (Regular n) M B →
        0<readers n M B ∧
        2^((u+1)^16*(logWidth (u+1))^4) * weighted n M B (fun A =>
          if rawMD n A + cap n d (u+1) 25 ((logWidth (u+1))^2)<opt n A then 1 else 0)
          ≤ 8*readers n M B := by
  obtain ⟨ex,u,d,F,lo,hi,ord,_,finish⟩ := Ticket.Scale.main n hn
  have pos := Nat.zero_lt_succ u
  have bound := Nat.le_of_lt hi
  refine ⟨ex,u,d,lo,hi,ord,log_both (by omega) pos bound (by decide),?_⟩
  intro M B r
  obtain ⟨many,_,_,x,y,_⟩ := finish _ _ r
  have s : (logWidth (u+1))^2≤(u+1)^(17-8) := Nat.le_trans (Nat.pow_le_pow_left (log_small pos) 2)
    (Nat.pow_le_pow_right pos (by decide))
  have h := scale_tail (b:=8) hn r (Nat.le_trans x y) pos bound (by decide)
    (Nat.pow_pos (show 0<logWidth (u+1) from Nat.zero_lt_succ _) (n:=2)) s
  rw [←Nat.pow_mul (logWidth (u+1))] at h
  exact ⟨many,h⟩

end BoardSpread
#print axioms BoardSpread.forty_two
