-- SPDX-License-Identifier: MIT
-- 不使用实期望。按整数层对次高斯尾求和，得到二阶矩及方差界。
import AvgGaussian
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {M K W : Nat} {X : Nat → Nat}

def distZ (x y : Nat) := (x-y)+(y-x)

theorem dist_ge (x y q : Nat) : q≤distZ x y ↔ x+q≤y ∨ y+q≤x := by
  unfold distZ;omega

theorem layer_cost (x u k : Nat) (h : x≤u*(k+1)) :
    x^2 ≤ u^2*(1+total k (fun i => (2*i+3)*(if u*(i+1)≤x then 1 else 0))) := by
  revert h
  induction k with
  | zero =>
    intro p
    simpa [total] using Nat.pow_le_pow_left p 2
  | succ j ih =>
    intro p
    rw [total]
    by_cases low : u*(j+1)≤x
    · rw [if_pos low,Nat.mul_one]
      have each (i : Nat) (hi : i<j) : (if u*(i+1)≤x then 1 else 0)=1 :=
        if_pos (Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) low)
      have add : total j (fun i => (2*i+3)*(if u*(i+1)≤x then 1 else 0))=
          total j (fun i => 2*i+3) := by
        apply total_change;intro i hi;rw [each i hi,Nat.mul_one]
      have odd (r : Nat) : 1+total r (fun i => 2*i+3)=(r+1)^2 := by
        induction r with
        | zero => decide
        | succ r e =>
          rw [total,←Nat.add_assoc,e]
          simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
          omega
      rw [add,show 1+(total j (fun i => 2*i+3)+(2*j+3))=(j.succ+1)^2 from odd (j+1),←Nat.mul_pow]
      exact Nat.pow_le_pow_left p _
    rw [if_neg low,Nat.mul_zero,Nat.add_zero]
    exact ih (by omega)

theorem weighted_stage (X : Nat → Nat) (h : ∀ i, 2^((i+1)^2)*X i≤8*W) (k : Nat) :
    2^k*total k (fun i => (2*i+3)*X i)+8*((2*k+5)*W)≤2^k*(40*W) := by
  induction k with
  | zero => simp only [total,Nat.pow_zero,Nat.one_mul];omega
  | succ k ih =>
    have high : 2^(k+1)*X k≤8*W := by
      refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) ?_)) (h k)
      rw [Nat.pow_two];exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
    have row := Nat.mul_le_mul_left (2*k+3) high
    rw [Nat.mul_left_comm (2*k+3) (2^(k+1)),Nat.mul_left_comm _ 8] at row
    rw [total,Nat.mul_add]
    have lhs : 2^k.succ*total k (fun i => (2*i+3)*X i)=2*(2^k*total k (fun i => (2*i+3)*X i)) := by
      rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc]
    have rhs : 2^k.succ*(40*W)=2*(2^k*(40*W)) := by
      rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc]
    rw [lhs,rhs]
    have step : 8*((2*k+3)*W)+8*((2*(k+1)+5)*W)=2*(8*((2*k+5)*W)) := by
      rw [←Nat.mul_add,←Nat.add_mul,Nat.mul_left_comm 2 8,←Nat.mul_assoc 2]
      rw [show 2*k+3+(2*(k+1)+5)=2*(2*k+5) by omega]
    omega

theorem weighted_stages (X : Nat → Nat) (h : ∀ i, 2^((i+1)^2)*X i≤8*W) (k : Nat) :
    total k (fun i => (2*i+3)*X i)≤40*W := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<2 by decide) (n:=k))
  exact Nat.le_trans (Nat.le_add_right _ _) (weighted_stage X h k)

end BoardSpread
#print axioms BoardSpread.layer_cost
#print axioms BoardSpread.weighted_stages
