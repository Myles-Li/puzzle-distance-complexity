-- SPDX-License-Identifier: MIT
-- 利用交换闭包，把逐格演练的累加值还原为原有无重复枚举上的均匀有限和。
import AvgShuffle
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n M r i j : Nat} {B : Nat → Board} {A C : Board}

theorem mix_sum (u : Roster (Regular n) M B) (h : r≤n*n) (w : Board → Nat) :
    total M (fun j => mix n w r (B j)) = mass r * total M (fun j => w (B j)) := by
  induction r with
  | zero => simp [mix,mass]
  | succ r ih =>
    have bd : r<n*n := h
    simp only [mix]
    rw [transpose M (r+1) (fun j i => mix n w r (take n r i (B j))),mass,
      Nat.mul_assoc,←ih (by omega),←total_const]
    apply total_change
    intro i hi
    exact (u.closed (take n r i) (fun _ a => take_ok a bd hi)
      (fun _ _ => swap_twice _ _ _) (mix n w r)).symm

theorem mix_exact (u : Roster (Regular n) M B) (a : Regular n A) (w : Board → Nat) :
    M * mix n w (n*n) A = mass (n*n) * total M (fun j => w (B j)) := by
  rw [←mix_sum u (Nat.le_refl _),←total_const]
  apply total_change
  intro i hi
  exact shuffle_equal a (u.ok i hi) (fun _ h k => by omega) (Nat.le_refl _) _

end BoardSpread
#print axioms BoardSpread.mix_exact
