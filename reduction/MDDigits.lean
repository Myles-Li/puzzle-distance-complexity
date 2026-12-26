-- SPDX-License-Identifier: MIT
/-!
按长度从小到大排列 (通过指定边, 不通过指定边) 的解数。
两个非负整数按位拼接后直接作严格比较。首个非空长度平票时拒绝。
-/
namespace MDBudget.Digits
abbrev Tally := Nat × Nat

def left (B : Nat) (z : Tally) := B*z.1
def right (B : Nat) (z : Tally) := B*z.2+(z.1+z.2)

def value (R : Nat) (f : Tally → Nat) : List Tally → Nat
  | [] => 0
  | z::zs => f z*R^zs.length+value R f zs

def first : List Tally → Prop
  | [] => False
  | z::zs => if z.1+z.2=0 then first zs else z.2<z.1

theorem low (B : Nat) (z : Tally) (t : z.1+z.2<B) :
    left B z<B*B ∧ right B z<B*B := by
  have a := Nat.mul_le_mul_left B (show z.1+1≤B by omega)
  have b := Nat.mul_le_mul_left B (show z.2+1≤B by omega)
  rw [Nat.mul_succ] at a b
  unfold left right
  omega

theorem sign (B : Nat) (z : Tally) (s : 0<z.1+z.2) (t : z.1+z.2<B) :
    (z.2<z.1 → right B z<left B z) ∧ (¬z.2<z.1 → left B z<right B z) := by
  unfold left right
  constructor
  · intro h
    have a := Nat.mul_le_mul_left B (show z.2+1≤z.1 by omega)
    rw [Nat.mul_succ] at a
    omega
  intro h
  have b := Nat.mul_le_mul_left B (show z.1≤z.2 by omega)
  omega

theorem less {a b R x y : Nat} (h : a<b) (t : x<R) :
    a*R+x<b*R+y := by
  have u := Nat.mul_le_mul_right R (show a+1≤b by omega)
  rw [Nat.succ_mul] at u
  omega

theorem limit (R : Nat) (f : Tally → Nat) (xs : List Tally)
    (h : ∀ z,z∈xs → f z<R) : value R f xs<R^xs.length := by
  induction xs with
  | nil => simp [value]
  | cons z xs ih =>
    have t := ih (fun i k => h i (List.mem_cons_of_mem _ k))
    have d := h z (List.mem_cons_self _ _)
    rw [value,List.length_cons,Nat.pow_succ,Nat.mul_comm _ R]
    exact less (y:=0) d t

theorem winning (B : Nat) (xs : List Tally)
    (h : ∀ z,z∈xs → z.1+z.2<B) :
    value (B*B) (right B) xs<value (B*B) (left B) xs ↔ first xs := by
  induction xs with
  | nil => simp [value,first]
  | cons z xs ih =>
    have t := h z (List.mem_cons_self _ _)
    have g : ∀ i,i∈xs → i.1+i.2<B := fun i k => h i (List.mem_cons_of_mem _ k)
    rw [value,value,first]
    by_cases e : z.1+z.2=0
    · have a : z.1=0 := by omega
      have b : z.2=0 := by omega
      rw [if_pos e]
      simpa only [left,right,a,b,Nat.mul_zero,Nat.zero_add,Nat.zero_mul] using ih g
    rw [if_neg e]
    have p := sign B z (by omega) t
    constructor
    · intro w
      by_cases k : z.2<z.1
      · exact k
      exact False.elim (Nat.lt_asymm w (less (p.2 k)
        (limit (B*B) (left B) xs (fun i u => (low B i (g i u)).1))))
    intro k
    exact less (p.1 k) (limit (B*B) (right B) xs (fun i u => (low B i (g i u)).2))

theorem bounded (L : Nat) (xs : List Tally) (h : ∀ z,z∈xs → z.1+z.2≤4^L) :
    let B := 4^L+1
    value (B*B) (right B) xs<value (B*B) (left B) xs ↔ first xs :=
  winning _ xs (fun z k => Nat.lt_succ_of_le (h z k))

#print axioms winning
#print axioms bounded
end MDBudget.Digits
