-- SPDX-License-Identifier: MIT
-- 对任意对角线锚点序列作整数插值。长为 h 的区间先用商作增量，
-- 再在最后 remainder 个位置各加一，保持区间内离散凸性。
import AdviceDiag
set_option maxHeartbeats 850000
namespace SizeGate.Diagonal
open Threshold Mode
variable {F : Family} {a h g i n r : Nat}

def ramp (h g i : Nat) := i*(g/h)+(i-(h-g%h))
def slope (h g i : Nat) := g/h+if h-g%h≤i then 1 else 0

theorem ramp_zero (h g : Nat) : ramp h g 0=0 := by simp [ramp]
theorem ramp_end (hh : 0<h) (g : Nat) : ramp h g h=g := by
  have a := Nat.mod_lt g hh
  have b := Nat.mod_add_div g h
  unfold ramp
  omega

theorem ramp_succ (h g i : Nat) : ramp h g (i+1)=ramp h g i+slope h g i := by
  unfold ramp slope
  rw [Nat.succ_mul]
  split <;> omega

theorem slope_band (h g i : Nat) : g/h≤slope h g i ∧ slope h g i≤g/h+1 := by
  unfold slope; split <;> omega
theorem slope_inc (h g i : Nat) : slope h g i ≤ slope h g (i+1) := by
  unfold slope; split <;> split <;> omega

theorem ramp_le (hh : 0<h) (hi : i≤h) (g : Nat) : ramp h g i≤g := by
  have a := Nat.mul_le_mul_right (g/h) hi
  have b := Nat.mod_add_div g h
  have c := Nat.mod_lt g hh
  unfold ramp; omega

def gap (F : Family) (a r : Nat) := anchor F a (r+1)-anchor F a r
theorem gap_range (F : Family) (r : Nat) (ha : 2≤a) :
    11*2^(a*r)≤gap F a r ∧ gap F a r<5*2^(a*(r+1)) := by
  have low : 4≤2^a := Nat.pow_le_pow_right (by decide : 0<2) ha
  have strong := Nat.mul_le_mul_left (2^(a*r)) low
  rw [← Nat.pow_add,← Nat.mul_succ] at strong
  change 2^(a*r)*4≤2^(a*(r+1)) at strong
  obtain ⟨l,r0⟩ := anchor_bounds F a r
  obtain ⟨u,v⟩ := anchor_bounds F a (r+1)
  unfold gap
  omega

theorem gap_add (F : Family) (r : Nat) (ha : 2≤a) :
    anchor F a r+gap F a r=anchor F a (r+1) := by
  have l := (gap_range F r ha).1
  have p := Nat.pow_pos (a:=2) (n:=a*r) (by decide)
  unfold gap at *
  omega

theorem square_scale (ha : 2≤a) (r : Nat) : 2^r≤2^(a*r) := by
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_right r (show 1≤a by omega)
  rwa [Nat.one_mul] at this

theorem rate_scale (ha : 2≤a) (r : Nat) :
    2^(a*r)=2^r*(2^r)^(a-1) := by
  rw [Nat.mul_comm a r,Nat.pow_mul]
  conv => lhs; rw [show a=(a-1)+1 by omega,Nat.pow_succ,Nat.mul_comm]

theorem quotient_range (F : Family) (r : Nat) (ha : 2≤a) :
    11*(2^r)^(a-1)≤gap F a r/2^r ∧
    gap F a r/2^r+1≤5*2^a*(2^r)^(a-1) := by
  have hp := Nat.pow_pos (a:=2) (n:=r) (by decide)
  obtain ⟨low,high⟩ := gap_range F r ha
  rw [rate_scale ha] at low
  rw [Nat.mul_succ,Nat.pow_add,rate_scale ha] at high
  constructor
  · apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.mul_assoc,Nat.mul_comm ((2^r)^(a-1))]; exact low
  apply Nat.lt_of_mul_lt_mul_left (a:=2^r)
  apply Nat.lt_of_le_of_lt (Nat.mul_div_le _ _)
  rw [Nat.mul_comm (2^r * (2^r)^(a-1)) (2^a),← Nat.mul_assoc 5 (2^a),
    ← Nat.mul_assoc (5*2^a) (2^r),Nat.mul_comm (5*2^a) (2^r),Nat.mul_assoc] at high
  exact high

theorem quotient_cross (F : Family) (r : Nat) (ha : 2≤a) :
    gap F a r/2^r+1≤gap F a (r+1)/2^(r+1) := by
  have g := (gap_range F r ha).2
  have l := (gap_range F (r+1) ha).1
  have u := square_scale ha (r+1)
  have v := Nat.mul_div_le (gap F a r) (2^r)
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
  rw [Nat.mul_comm,Nat.mul_succ (2^(r+1)),Nat.pow_succ 2 r,Nat.mul_comm (2^r) 2,Nat.mul_assoc]
  rw [Nat.pow_succ 2 r] at u
  omega

end SizeGate.Diagonal
#print axioms SizeGate.Diagonal.quotient_range
#print axioms SizeGate.Diagonal.quotient_cross
