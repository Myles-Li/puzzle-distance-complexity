/-
SPDX-License-Identifier: MIT
在任意枚举顺序下，扣除两个不相交的二部非逆序对集合。
每个指标 A,B,C,D 只取零或一。
-/
import Measures
open ClearRows Parking
namespace OptimalSearch.Sliding.Hard
set_option maxHeartbeats 1050000
variable {T : Type}

def bit (f : T → Bool) (i : T) : Nat := if f i then 1 else 0

def off (A B : T → Bool) (i j : T) :=
  bit A i * bit B j + bit B i * bit A j

def heat (A B : T → Bool) (i : T) (l : List T) :=
  bit A i * num l B + bit B i * num l A

theorem bit_le (f : T → Bool) (i : T) : bit f i≤1 := by unfold bit; split <;> omega

theorem num_cons (f : T → Bool) (i : T) (l : List T) :
    num (i::l) f=bit f i + num l f := by
  unfold num bit
  rw [List.filter_cons]; split <;> simp [Nat.add_comm]

theorem heat_cons (A B : T → Bool) (i j : T) (l : List T) :
    heat A B i (j::l) = off A B i j + heat A B i l := by
  unfold heat off
  rw [num_cons,num_cons,Nat.mul_add,Nat.mul_add]
  omega

theorem product_cons (A B : T → Bool) (i : T) (l : List T)
    (excl : bit A i + bit B i ≤ 1) :
    num (i::l) A * num (i::l) B = num l A * num l B + heat A B i l := by
  have vanish : bit A i * bit B i=0 := by
    by_cases a : bit A i=0
    · simp [a]
    · have b : bit B i=0 := by omega
      simp [b]
  unfold heat
  rw [num_cons,num_cons,Nat.add_mul,Nat.mul_add,Nat.mul_add,vanish,Nat.mul_comm (num l A) (bit B i)]
  omega

theorem off_le (A B : T → Bool) (i j : T) : off A B i j ≤ bit A i + bit B i := by
  have a := Nat.mul_le_mul_left (bit A i) (bit_le B j)
  have b := Nat.mul_le_mul_left (bit B i) (bit_le A j)
  rw [Nat.mul_one] at a b
  exact Nat.add_le_add a b

theorem off_zero {A B : T → Bool} {i j : T}
    (no : ¬ (A i=true ∧ B j=true)) (no' : ¬ (A j=true ∧ B i=true)) :
    off A B i j=0 := by
  unfold off bit
  by_cases a : A i=true
  · have b : B j≠true := fun h => no ⟨a,h⟩
    by_cases d : A j=true
    · have c : B i≠true := fun h => no' ⟨d,h⟩
      simp [b,c]
    · simp [b,d]
  · by_cases d : A j=true
    · have c : B i≠true := fun h => no' ⟨d,h⟩
      simp [a,c]
    · simp [a,d]

theorem omitted_pairs (f g : T → Int) (A B C D : T → Bool) (l : List T)
    (disjoint : ∀ i, bit A i + bit B i + bit C i + bit D i ≤ 1)
    (first : ∀ i j, A i=true → B j=true → pairFee f g i j=0)
    (second : ∀ i j, C i=true → D j=true → pairFee f g i j=0) :
    2*(inv f g l + num l A * num l B + num l C * num l D) ≤ l.length*l.length := by
  have point (i j : T) : pairFee f g i j + off A B i j + off C D i j ≤ 1 := by
    by_cases fee : pairFee f g i j=0
    · have a := off_le A B i j
      have c := off_le C D i j
      have := disjoint i
      omega
    · have rev : pairFee f g j i≠0 := by
        unfold pairFee at fee ⊢
        rw [disagree_symm]; exact fee
      have ab : off A B i j=0 := off_zero
        (fun h => fee (first i j h.1 h.2)) (fun h => rev (first j i h.1 h.2))
      have cd : off C D i j=0 := off_zero
        (fun h => fee (second i j h.1 h.2)) (fun h => rev (second j i h.1 h.2))
      rw [ab,cd]
      unfold pairFee disagree; split <;> omega
  have one (i : T) (xs : List T) :
      rowFee f g i xs + heat A B i xs + heat C D i xs ≤ xs.length := by
    induction xs with
    | nil => simp [rowFee,heat,num]
    | cons j xs ih =>
      have := point i j
      rw [rowFee,heat_cons,heat_cons,List.length_cons]
      omega
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    have excl := disjoint i
    have here := one i l
    rw [inv,product_cons A B _ _ (by omega),product_cons C D _ _ (by omega),
        List.length_cons,Nat.succ_mul l.length,Nat.mul_succ l.length]
    omega

#print axioms omitted_pairs
end OptimalSearch.Sliding.Hard
