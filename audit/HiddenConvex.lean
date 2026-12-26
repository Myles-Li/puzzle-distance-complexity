-- SPDX-License-Identifier: MIT
-- 双二进制反例的加强。对任意 a≥2，误差只有一单位，同时严格递增、离散凸。
import AdviceSharp
set_option maxHeartbeats 800000
namespace SizeGate.Diagonal
open Threshold Mode
variable {n a : Nat}

def stepPow (a n : Nat) := (n+1)^a - n^a
theorem stepPow_eq (a n : Nat) : n^a+stepPow a n=(n+1)^a :=
  Nat.add_sub_of_le (Nat.pow_le_pow_left (Nat.le_succ _) _)
theorem stepPow_pos (n : Nat) (ha : 0<a) : 0<stepPow a n :=
  Nat.sub_pos_of_lt (pow_strict (Nat.lt_succ_self n) ha)

theorem stepPow_succ (a n : Nat) :
    stepPow (a+1) n=(n+1)*stepPow a n+n^a := by
  have e := stepPow_eq a n
  change (n+1)^(a+1)-n^(a+1)=(n+1)*stepPow a n+n^a
  rw [Nat.pow_succ,Nat.pow_succ n,← e,Nat.add_mul,Nat.mul_succ (n^a),
    Nat.mul_comm (stepPow a n) (n+1),Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_comm]

theorem stepPow_mono (a n : Nat) : stepPow a n≤stepPow a (n+1) := by
  induction a with
  | zero => simp [stepPow]
  | succ a ih =>
    rw [stepPow_succ,stepPow_succ]
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_succ _) ih) (Nat.pow_le_pow_left (Nat.le_succ _) _)

theorem stepPow_gap (n : Nat) (ha : 2≤a) : stepPow a n+2≤stepPow a (n+1) := by
  cases a with
  | zero => omega
  | succ a =>
    have p := stepPow_pos n (by omega : 0<a)
    have eq := stepPow_eq a n
    have h := Nat.mul_le_mul_left (n+1+1) (stepPow_mono a n)
    rw [Nat.succ_mul (n+1) (stepPow a n)] at h
    rw [stepPow_succ,stepPow_succ]
    omega

theorem hidden_near (L : Bits → Prop) (a n : Nat) :
    n^a≤hidden L a n ∧ hidden L a n≤n^a+1 := by
  unfold hidden; split <;> omega

theorem hidden_strict (L : Bits → Prop) (ha : 2≤a) (n : Nat) :
    hidden L a n<hidden L a (n+1) := by
  cases n with
  | zero =>
    have same : (bits 0).drop 2=(bits 1).drop 2 := by decide
    unfold hidden
    rw [same]
    exact Nat.add_lt_add_right (pow_strict (Nat.lt_succ_self _) (by omega)) _
  | succ n =>
    have g := stepPow_gap n ha
    have e := stepPow_eq a (n+1)
    have x := (hidden_near L a (n+1)).2
    have y := (hidden_near L a (n+1+1)).1
    omega

theorem hidden_derivative (L : Bits → Prop) (a n : Nat) :
    stepPow a n≤delta (hidden L a) n+1 ∧ delta (hidden L a) n≤stepPow a n+1 := by
  have e := stepPow_eq a n
  have x := hidden_near L a n
  have y := hidden_near L a (n+1)
  unfold delta
  omega

theorem hidden_convex (L : Bits → Prop) (ha : 2≤a) (n : Nat) :
    delta (hidden L a) n≤delta (hidden L a) (n+1) := by
  have x := (hidden_derivative L a n).2
  have y := (hidden_derivative L a (n+1)).1
  have z := stepPow_gap n ha
  omega

theorem binary_barrier (L : Bits → Prop) (ha : 2≤a) :
    ∃ D : Nat → Nat,
      (∀ n, n^a≤D n ∧ D n≤n^a+1) ∧
      (∀ n, D n<D (n+1)) ∧
      (∀ n, delta D n≤delta D (n+1)) ∧
      (∀ n, stepPow a n≤delta D n+1 ∧ delta D n≤stepPow a n+1) ∧
      (∀ x, (L x ↔ Gate (threshold D) binary (wrapQuery a x)) ∧
        (wrapQuery a x).length≤(a+1)*(x.length+2)+1) :=
  ⟨hidden L a,hidden_near L a,hidden_strict L ha,hidden_convex L ha,
    hidden_derivative L a,fun x => hidden_reduction L x (by omega)⟩

end SizeGate.Diagonal
#print axioms SizeGate.Diagonal.stepPow_gap
#print axioms SizeGate.Diagonal.hidden_convex
#print axioms SizeGate.Diagonal.binary_barrier
