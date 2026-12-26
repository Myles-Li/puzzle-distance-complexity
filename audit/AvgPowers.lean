-- SPDX-License-Identifier: MIT
-- 指数矩的整数尺度。以下简证 (1+1/z)^z 位于 2 与 4 之间，避免实数及对数库。
import AvgUniform
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {x z k t m : Nat}

theorem quad_step (h : x≤2*z) : (z+1)*x^2 ≤ z*(x+1)^2 := by
  have b := Nat.mul_le_mul_right x h
  rw [Nat.mul_assoc,Nat.two_mul] at b
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem decrement (h : k≤z) : (z+1)^k*(2*z-k)^2 ≤ z^k*(2*z)^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let x := 2*z-(k+1)
    have e : x+1=2*z-k := by dsimp only [x];omega
    have u := Nat.mul_le_mul_left ((z+1)^k) (quad_step (z:=z) (x:=x) (by dsimp only [x];omega))
    rw [e,←Nat.mul_assoc,←Nat.pow_succ,Nat.mul_left_comm _ z] at u
    rw [Nat.pow_succ z k,Nat.mul_comm (z^k),Nat.mul_assoc]
    exact Nat.le_trans u (Nat.mul_le_mul_left _ (ih (by omega)))

theorem remove_right {a b c : Nat} (h : a*c≤b*c) (p : 0<c) : a≤b := by
  rw [Nat.mul_comm a,Nat.mul_comm b] at h
  exact Nat.le_of_mul_le_mul_left h p

theorem gain (p : 0<z) : (z+1)^z≤4*z^z := by
  have e := decrement (Nat.le_refl z)
  rw [show 2*z-z=z by omega,Nat.mul_pow,show 2^2=4 by decide,
    ←Nat.mul_assoc,Nat.mul_comm _ 4] at e
  exact remove_right e (Nat.pow_pos p)

theorem grow (z k : Nat) : (z+k)*z^k ≤ z*(z+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := Nat.mul_le_mul_right (z+1) ih
    rw [Nat.mul_assoc z,←Nat.pow_succ] at a
    refine Nat.le_trans ?_ a
    rw [Nat.pow_succ z,←Nat.mul_assoc,Nat.mul_right_comm (z+(k+1)),Nat.mul_right_comm (z+k)]
    apply Nat.mul_le_mul_right
    rw [←Nat.add_assoc,Nat.succ_mul,Nat.mul_succ]
    omega

theorem gain_low (p : 0<z) : 2*z^z≤(z+1)^z := by
  have h := grow z z
  rw [←Nat.two_mul,Nat.mul_comm 2,Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h p

theorem scales (p : 0<z) (h : m≤t*z) :
    (z+1)^m ≤ 2^(2*t)*z^m := by
  let j := t*z-m
  have e : m+j=t*z := by dsimp only [j];omega
  apply remove_right _ (Nat.pow_pos p (n:=j))
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ z) j)) ?_
  rw [←Nat.pow_add,Nat.mul_assoc,←Nat.pow_add,e,Nat.mul_comm t z,
    Nat.pow_mul,Nat.pow_mul 2,Nat.pow_mul z,Nat.pow_two,←Nat.mul_pow]
  exact Nat.pow_le_pow_left (gain p) _

theorem scales_low (p : 0<z) (t : Nat) :
    2^t*z^(z*t)≤(z+1)^(z*t) := by
  rw [Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow]
  exact Nat.pow_le_pow_left (gain_low p) _

end BoardSpread
#print axioms BoardSpread.scales
#print axioms BoardSpread.scales_low
