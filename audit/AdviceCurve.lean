-- SPDX-License-Identifier: MIT
-- 递增且离散凸的统一反例。相邻增量本身也有双侧幂次界。
import AdviceRamp
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace SizeGate.Diagonal
open Threshold Mode
variable {F : Family} {a r n : Nat}

def panel (F : Family) (a r n : Nat) :=
  anchor F a r + ramp (2^r) (gap F a r) (n-2^r)
def curve (F : Family) (a n : Nat) :=
  if n=0 then 0 else panel F a n.log2 n

theorem curve_anchor (F : Family) (a r : Nat) : curve F a (2^r)=anchor F a r := by
  have n0 := Nat.ne_of_gt (Nat.pow_pos (a:=2) (n:=r) (by decide))
  simp [curve,n0,log_pow,panel,ramp_zero]

theorem panel_closed (F : Family) (ha : 2≤a) (low : 2^r≤n) (high : n≤2^(r+1)) :
    curve F a n=panel F a r n := by
  rcases Nat.eq_or_lt_of_le high with e|lt
  · subst n
    rw [curve_anchor,panel,show 2^(r+1)-2^r=2^r by rw [Nat.pow_succ]; omega,
      ramp_end (Nat.pow_pos (by decide)),gap_add F r ha]
  have nz := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) low)
  rw [curve,if_neg nz,log_in_block low lt]

def delta (D : Nat → Nat) (n : Nat) := D (n+1)-D n

theorem exact_delta (F : Family) (ha : 2≤a) (low : 2^r≤n) (high : n<2^(r+1)) :
    curve F a (n+1)=curve F a n+slope (2^r) (gap F a r) (n-2^r) := by
  rw [panel_closed F ha (Nat.le_succ_of_le low) high,panel_closed F ha low (Nat.le_of_lt high)]
  unfold panel
  rw [show n+1-2^r=n-2^r+1 by omega,ramp_succ,Nat.add_assoc]

theorem delta_slope (F : Family) (ha : 2≤a) (low : 2^r≤n) (high : n<2^(r+1)) :
    delta (curve F a) n=slope (2^r) (gap F a r) (n-2^r) := by
  rw [delta,exact_delta F ha low high,Nat.add_sub_cancel_left]

theorem enclosure (F : Family) (ha : 2≤a) (low : 2^r≤n) (high : n<2^(r+1)) :
    4*2^(a*r)≤curve F a n ∧ curve F a n<5*2^(a*(r+1)) := by
  rw [panel_closed F ha low (Nat.le_of_lt high)]
  unfold panel
  constructor
  · exact Nat.le_trans (anchor_bounds F a r).1 (Nat.le_add_right _ _)
  have le : n-2^r≤2^r := by rw [Nat.pow_succ] at high; omega
  have u := Nat.add_le_add_left (ramp_le (Nat.pow_pos (by decide)) le (gap F a r)) (anchor F a r)
  rw [gap_add F r ha] at u
  exact Nat.lt_of_le_of_lt u (anchor_bounds F a (r+1)).2

theorem powers (r a : Nat) : (2^r)^a=2^(a*r) := by rw [← Nat.pow_mul,Nat.mul_comm r a]
theorem within_factors (low : 2^r≤n) (high : n<2^(r+1)) (b : Nat) :
    (2^r)^b≤n^b ∧ n^b≤2^b*(2^r)^b := by
  refine ⟨Nat.pow_le_pow_left low b,?_⟩
  have e := Nat.pow_le_pow_left (Nat.le_of_lt high) b
  rw [Nat.pow_succ 2 r,Nat.mul_comm (2^r) 2,Nat.mul_pow] at e
  exact e

theorem growth (F : Family) (ha : 2≤a) :
    Lower (curve F a) a a ∧ Upper (curve F a) a (a+3) := by
  have both : ∀ n, 2≤n → n^a≤2^a*curve F a n ∧ curve F a n≤2^(a+3)*n^a := by
    intro n hn
    have low := Nat.log2_self_le (by omega : n≠0)
    have high : n<2^(n.log2+1) := in_width n
    obtain ⟨lo,hi⟩ := enclosure F ha low high
    obtain ⟨l,u⟩ := within_factors low high a
    rw [powers] at l u
    constructor
    · exact Nat.le_trans u (Nat.mul_le_mul_left _ (by omega))
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_comm (2^(a*n.log2)) (2^a),
      ← Nat.mul_assoc 5] at hi
    apply Nat.le_trans (Nat.le_of_lt hi)
    rw [Nat.pow_add,Nat.mul_comm (2^a) (2^3)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) l
  exact ⟨fun n hn => (both n hn).1,fun n hn => (both n hn).2⟩

theorem derivative (F : Family) (ha : 2≤a) (hn : 0<n) :
    11*n^(a-1)≤2^(a-1)*delta (curve F a) n ∧
    delta (curve F a) n≤5*2^a*n^(a-1) := by
  have low := Nat.log2_self_le (Nat.ne_of_gt hn)
  have high : n<2^(n.log2+1) := in_width n
  obtain ⟨l,u⟩ := within_factors low high (a-1)
  rw [delta_slope F ha low high]
  obtain ⟨d,e⟩ := slope_band (2^n.log2) (gap F a n.log2) (n-2^n.log2)
  obtain ⟨s,t⟩ := quotient_range F n.log2 ha
  constructor
  · apply Nat.le_trans (Nat.mul_le_mul_left 11 u)
    rw [Nat.mul_left_comm 11]
    exact Nat.mul_le_mul_left _ (Nat.le_trans s d)
  exact Nat.le_trans e (Nat.le_trans t (Nat.mul_le_mul_left _ l))

theorem strict_step (F : Family) (ha : 2≤a) (n : Nat) :
    curve F a n<curve F a (n+1) := by
  cases n with
  | zero =>
    have eq : curve F a 1=anchor F a 0 := curve_anchor F a 0
    have l := (anchor_bounds F a 0).1
    rw [Nat.mul_zero,Nat.pow_zero,Nat.mul_one] at l
    rw [eq,curve,if_pos rfl]; omega
  | succ n =>
    have low := Nat.log2_self_le (Nat.succ_ne_zero n)
    have high : n+1<2^((n+1).log2+1) := in_width _
    rw [exact_delta F ha low high]
    have p := Nat.pow_pos (a:=2) (n:=(n+1).log2) (by decide)
    have le := Nat.le_trans (quotient_range F (n+1).log2 ha).1
      (slope_band _ _ (n+1-2^(n+1).log2)).1
    have nz := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide : 0<11) (Nat.pow_pos p)) le
    exact Nat.lt_add_of_pos_right nz

theorem convex (F : Family) (ha : 2≤a) (n : Nat) :
    delta (curve F a) n≤delta (curve F a) (n+1) := by
  by_cases e : n=0
  · subst n
    have eq : curve F a 1=anchor F a 0 := curve_anchor F a 0
    have u := (anchor_bounds F a 0).2
    rw [Nat.mul_zero,Nat.pow_zero,Nat.mul_one] at u
    have s := Nat.le_trans (quotient_range F 0 ha).1 (slope_band _ _ (1-2^0)).1
    rw [Nat.pow_zero,Nat.one_pow,Nat.mul_one] at s
    rw [delta_slope (r:=0) (n:=1) F ha (by decide) (by decide),delta,eq,Nat.pow_zero]
    omega
  let r := n.log2
  have low : 2^r≤n := Nat.log2_self_le e
  have high : n<2^(r+1) := in_width _
  rw [delta_slope F ha low high]
  by_cases edge : n+1=2^(r+1)
  · rw [delta_slope F ha (Nat.le_of_eq edge.symm)
      (Nat.lt_of_le_of_lt (Nat.le_of_eq edge) (Nat.pow_lt_pow_of_lt (by decide) (Nat.lt_succ_self _)))]
    exact Nat.le_trans (slope_band _ _ _).2
      (Nat.le_trans (quotient_cross F r ha) (slope_band _ _ _).1)
  rw [delta_slope F ha (Nat.le_succ_of_le low) (show n+1<2^(r+1) by omega),
      show n+1-2^r=n-2^r+1 by omega]
  exact slope_inc _ _ _

end SizeGate.Diagonal
#print axioms SizeGate.Diagonal.curve_anchor
#print axioms SizeGate.Diagonal.growth
#print axioms SizeGate.Diagonal.derivative
#print axioms SizeGate.Diagonal.strict_step
#print axioms SizeGate.Diagonal.convex
