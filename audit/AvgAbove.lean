-- SPDX-License-Identifier: MIT
-- 从整数延拓量恢复未取整的真实观测量。乘以样本数后表达精确均值，无舍入。
import AvgCenterTail
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n M z k t d : Nat} {A : Board} {B : Nat → Board} {F : Board → Nat}

theorem weighted_lower (r : Roster (Regular n) M B) (F : Board → Nat) :
    unit n*weighted n M B (extend n F) ≤ weighted n M B F := by
  unfold weighted
  rw [←total_mul]
  apply total_mono
  intro i hi
  by_cases e : wins n (B i)
  · simpa only [accept,if_pos e,Nat.one_mul] using extend_lo (r.ok _ hi) e F
  simp [accept,e]

theorem threshold (hn : 5≤n) (r : Roster (Regular n) M B) (h : stable n F)
    (a : Regular n A) (w : wins n A)
    (large : weighted n M B F + readers n M B*(unit n*(d+1)) ≤ readers n M B*F A) :
    weighted n M B (extend n F)+readers n M B*d < readers n M B*extend n F A := by
  have pos : 0<readers n M B := by
    have eq : 2*readers n M B=M := half_all hn r
    obtain ⟨_,lt,_⟩ := r.covers _ a
    omega
  have low := weighted_lower r F
  have high := Nat.mul_lt_mul_of_pos_left (extend_hi hn a w h) pos
  rw [Nat.mul_left_comm (readers n M B),Nat.mul_succ (readers n M B),Nat.mul_add] at high
  rw [Nat.mul_left_comm (readers n M B),Nat.mul_succ (readers n M B),Nat.mul_add] at large
  apply Nat.lt_of_not_ge
  intro no
  have bad := Nat.mul_le_mul_left (unit n) no
  rw [Nat.mul_add] at bad
  omega

noncomputable def upper (n M : Nat) (B : Nat → Board) (F : Board → Nat) (q : Nat) :=
  weighted n M B (fun A =>
    if weighted n M B F + readers n M B*q ≤ readers n M B*F A then 1 else 0)

theorem one_side (hn : 5≤n) (r : Roster (Regular n) M B) (h : stable n F)
    (p : 0<z) (room : n*n≤t*z^2) (k : Nat) :
    2^k*upper n M B F (unit n*(z*(2*t+k)+1)) ≤ 4*readers n M B := by
  let q := unit n*(z*(2*t+k)+1)
  let R := fun A => accept n A*(if weighted n M B F + readers n M B*q≤readers n M B*F A then 1 else 0)
  apply centered (R:=R) (k:=k) hn r (extend_lip hn F) _ p room
  intro A a
  by_cases w : wins n A
  · by_cases y : weighted n M B F + readers n M B*q≤readers n M B*F A
    · exact .inr ⟨by simp [R,accept,w,y],threshold hn r h a w y⟩
    exact .inl (by simp [R,accept,w,y])
  exact .inl (by simp [R,accept,w])
end BoardSpread
#print axioms BoardSpread.one_side
