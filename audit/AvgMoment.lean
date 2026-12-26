-- SPDX-License-Identifier: MIT
-- 有限置换的双样本指数矩。两权函数在每个盘面上的乘积有统一上界。
import AvgPair
import AvgCouple
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n M z r H : Nat} {A : Board} {B : Nat → Board} {X Y : Board → Nat}

theorem moment_mix (hx : slow n z X) (hy : slow n z Y)
    (diag : ∀ A, Regular n A → X A * Y A ≤ H) (a : Regular n A) (h : r≤n*n) :
    (z^2)^r*(mix n X r A*mix n Y r A)≤(z^2+1)^r*(mass r*(mass r*H)) := by
  induction r generalizing A with
  | zero => simpa only [mix,mass,Nat.pow_zero,Nat.one_mul] using diag A a
  | succ r ih =>
    let F := fun i => mix n X r (take n r i A)
    let G := fun i => mix n Y r (take n r i A)
    have step := pair_sum (X:=F) (Y:=G) (r:=r+1)
      (fun _ _ hi hj => slow_row hx a h hi hj)
      (fun _ _ hi hj => slow_row hy a h hi hj)
      (fun _ hi => ih (take_ok a h hi) (by omega))
    rw [mix,mix,mass,Nat.pow_succ,Nat.pow_succ (z^2+1)]
    refine Nat.le_trans step (Nat.le_of_eq ?_)
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem moment (u : Roster (Regular n) M B) (hx : slow n z X) (hy : slow n z Y)
    (diag : ∀ A, Regular n A → X A * Y A ≤ H) :
    (z^2)^(n*n)*(total M (fun i => X (B i))*total M (fun i => Y (B i)))≤
      (z^2+1)^(n*n)*(M*(M*H)) := by
  by_cases m0 : M=0
  · subst M;simp [total]
  have a := u.ok 0 (by omega)
  let d := mass (n*n)
  have positive : 0<d*d := Nat.mul_pos (mass_pos _) (mass_pos _)
  apply Nat.le_of_mul_le_mul_left _ positive
  have b := Nat.mul_le_mul_left (M*M) (moment_mix hx hy diag a (Nat.le_refl _))
  have e : (M*M)*(mix n X (n*n) (B 0)*mix n Y (n*n) (B 0)) =
      (d*d)*(total M (fun i => X (B i))*total M (fun i => Y (B i))) := by
    rw [Nat.mul_mul_mul_comm,mix_exact u a X,mix_exact u a Y,Nat.mul_mul_mul_comm]
  rw [Nat.mul_left_comm (M*M),e] at b
  simpa only [d,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using b

end BoardSpread
#print axioms BoardSpread.moment
