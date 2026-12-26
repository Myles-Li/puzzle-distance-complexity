-- SPDX-License-Identifier: MIT
import GridLandscape

/-!
线性距离与指数个码字并存的初等构造。挑选一行时，每对不同输入
恰好被一半候选行区分。以下只用有限和与自然数，避免实数概率。
-/
namespace Grid.Dense
open PuzzleLogic SwitchCost Valley
variable {m n : Nat} {A B : Type}

theorem sum_map (f : B → Nat) (g : A → B) (xs : List A) :
    sum f (xs.map g) = sum (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,sum,ih];rfl

theorem sum_cat (f : A → Nat) (xs ys : List A) :
    sum f (xs ++ ys) = sum f xs + sum f ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [List.cons_append,sum,sum,ih];omega

theorem sum_const (k : Nat) (xs : List A) : sum (fun _ => k) xs = k*xs.length := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem sum_mul (k : Nat) (f : A → Nat) (xs : List A) :
    sum (fun x => k*f x) xs = k*sum f xs := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum,ih,sum,Nat.mul_add]

theorem sum_bound {f g : A → Nat} (xs : List A) (le : ∀ x, f x ≤ g x) : sum f xs ≤ sum g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (le x) ih

theorem bounded_by_sum (xs : List A) (f : A → Nat) {x : A} (mem : x ∈ xs) : f x ≤ sum f xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [sum]
    rcases List.mem_cons.mp mem with rfl|later
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih later) (Nat.le_add_left _ _)

theorem exchange (f : A → B → Nat) (xs : List A) (ys : List B) :
    sum (fun x => sum (f x) ys) xs = sum (fun y => sum (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp only [sum,sum_const,Nat.zero_mul]
  | cons x xs ih =>
    rw [sum,ih]
    exact (sum_add _ _ _).symm

def tail (x : Bits (m+1)) : Bits m := fun i => x i.succ

def parity : (m : Nat) → Bits m → Bits m → Bool
  | 0,_,_ => false
  | m+1,a,x => bx (a 0 && x 0) (parity m (tail a) (tail x))

def gain (x y a : Bits m) := if parity m a x = parity m a y then 2 else 1

theorem parity_cons (x : Bits (m+1)) (a : Bits m) (b : Bool) :
    parity (m+1) (consBit b a) x = bx (b && x 0) (parity m a (tail x)) := by
  have small : tail (consBit b a) = a := funext (consBit_tail _ _)
  rw [parity,consBit_head,small]

theorem halves (x y : Bits (m+1)) (a : Bits m) :
    gain x y (consBit false a)+gain x y (consBit true a) =
      if x 0 = y 0 then 2*gain (tail x) (tail y) a else 3 := by
  simp only [gain,parity_cons]
  cases x 0 <;> cases y 0 <;> cases parity m a (tail x) <;> cases parity m a (tail y) <;> decide

theorem balanced (x y : Bits m) (ne : x ≠ y) :
    2*sum (gain x y) (words m) = 3*2^m := by
  induction m with
  | zero => exact False.elim (ne (funext (fun i => Fin.elim0 i)))
  | succ m ih =>
    rw [words,sum_cat,sum_map,sum_map,←sum_add]
    simp only [halves]
    by_cases eq : x 0 = y 0
    · have diff : tail x ≠ tail y := by
        intro wrong
        exact ne (funext (fun i => Fin.cases eq (fun j => congrFun wrong j) i))
      simp only [if_pos eq,sum_mul,Nat.pow_succ]
      have e : 2*sum (fun a => gain (tail x) (tail y) a) (words m) = 3*2^m := ih _ _ diff
      omega
    simp only [if_neg eq,sum_const,words_size,Nat.pow_succ]
    omega

#print axioms exchange
#print axioms balanced
end Grid.Dense
