-- SPDX-License-Identifier: MIT
-- 每个刻度只占八位。留出的 Q 个空块吸收下三角及低阶项。
import PrimeMarks
import QWeightFinal
set_option maxHeartbeats 1400000
noncomputable section
namespace SquareProjection
open SharedLine CubeGap
open WeightProjection (Bits Binary pow2_lower)
def pitch (_ _ : Nat) := 8
def base (m r : Nat) := 2^pitch m r
def H (m r : Nat) := (8*r+24)*(8*G m)
def S (m r : Nat) := H m r - 16*G m
def E (m r : Nat) := H m r + 2*S m r
def P (m r : Nat) := base m r ^ H m r
def U (m r : Nat) := base m r ^ E m r

variable {m r i j a b : Nat}

theorem height (m r : Nat) :
    192*G m ≤ H m r ∧ S m r + 16*G m = H m r ∧ E m r + 32*G m = 3*H m r := by
  have lb := Nat.mul_le_mul_right (8*G m) (show 24 ≤ 8*r+24 by omega)
  change 24*(8*G m) ≤ H m r at lb
  unfold E S
  omega

theorem mark_pos (hi : i < m) : Q m ≤ f m i := by
  have := (mark_band hi).1; have := bigG m; omega

theorem mark_small (hi : i < m) (r : Nat) : f m i < S m r := by
  have := height m r;have := mark_band hi;have := sizeG m;omega

theorem base_eq (m r : Nat) : base m r = 256 := rfl

theorem base_lower (m r : Nat) : 2 ≤ base m r := by rw [base_eq]; decide
theorem base_pos (m r : Nat) : 0 < base m r := Nat.lt_of_lt_of_le (by decide : 0<2) (base_lower m r)

theorem big (m r : Nat) : 17*((m+1)^3) < base m r ^ Q m := by
  have e := Nat.pow_le_pow_left (pow2_lower m) 3
  rw [←Nat.pow_mul] at e
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show 5+m*3 ≤ pitch m r * Q m by unfold pitch;have := (prime m).1;omega)
  rw [Nat.pow_add,show 2^5=32 by decide] at b
  rw [Nat.pow_mul 2 (pitch m r)] at b
  change 32*2^(m*3) ≤ base m r ^ Q m at b
  have u : 0<(m+1)^3 := Nat.pow_pos (by omega)
  omega

theorem pow_pos (m r z : Nat) : 0 < base m r ^ z := Nat.pow_pos (base_pos m r)

theorem powers (h : i ≤ j) (m r : Nat) : base m r ^ i ≤ base m r ^ j :=
  Nat.pow_le_pow_right (base_pos m r) h

end SquareProjection
#print axioms SquareProjection.big

