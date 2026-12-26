/-
SPDX-License-Identifier: MIT
逐牌逐轴共同预算。true 代表竖直，false 代表水平。
-/
import Search
set_option maxHeartbeats 600000
namespace OptimalSearch

abbrev Full (T : Type) := T × Bool
abbrev Tag (T : Type) := Option T × Bool
variable {T A X : Type}

def forget [DecidableEq T] (P : List T) (a : Full T) : Tag T :=
  ((if a.1 ∈ P then some a.1 else none),a.2)

def count [DecidableEq A] (a : A) : List A → Nat
  | [] => 0
  | x::xs => (if a=x then 1 else 0)+count a xs

inductive Charged (R : X → A → X → Prop) (s : X) : List A → X → Prop where
  | root : Charged R s [] s
  | snoc {xs : List A} {x y : X} {a : A} (p : Charged R s xs x) (e : R x a y) :
      Charged R s (xs ++ [a]) y

def Fits [DecidableEq T] (P : List T) (w : List (Full T)) (l : List (Tag T)) :=
  ∀ a, count a l ≤ count a (w.map (forget P))

end OptimalSearch

namespace OptimalSearch
variable {A T : Type}

def total : List Nat → Nat
  | [] => 0
  | x::xs => x + total xs

def Distinct : List A → Prop
  | [] => True
  | i::l => i ∉ l ∧ Distinct l

def copies (a : A) : Nat → List A
  | 0 => []
  | n+1 => a::copies a n
def cash (wV wH : T → Nat) : List T → List (Full T)
  | [] => []
  | i::xs => copies (i,true) (wV i) ++ copies (i,false) (wH i) ++ cash wV wH xs

theorem length_copies (a : A) (n : Nat) : (copies a n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [copies,ih]

theorem length_cash (all : List T) (wV wH : T → Nat) :
    (cash wV wH all).length = total (all.map wV) + total (all.map wH) := by
  induction all with
  | nil => rfl
  | cons i xs ih =>
    simp only [cash,List.length_append,length_copies,ih,List.map_cons,total]
    omega

theorem count_add [DecidableEq A] (a : A) (xs ys : List A) :
    count a (xs ++ ys) = count a xs + count a ys := by
  induction xs with
  | nil => simp [count]
  | cons i xs ih =>
    change (if a=i then 1 else 0) + count a (xs ++ ys) =
      ((if a=i then 1 else 0) + count a xs) + count a ys
    rw [ih,Nat.add_assoc]

theorem copies_pay [DecidableEq A] (a : A) (f : T → A) (x : T) (n : Nat) :
    count a ((copies x n).map f) = if a=f x then n else 0 := by
  induction n with
  | zero => simp [copies,count]
  | succ n ih =>
    simp only [copies,List.map_cons,count,ih]
    by_cases e : a=f x <;> simp [e,Nat.add_comm]

variable [DecidableEq T]

theorem tracked_cash (all : List T) (ha : Distinct all) (wV wH : T → Nat)
    (P : List T) (i : T) (axis : Bool) (hi : i∈P) :
    count (some i,axis) ((cash wV wH all).map (forget P)) =
    if i∈all then (if axis then wV i else wH i) else 0 := by
  induction all with
  | nil => simp [cash,count]
  | cons j xs ih =>
    have : j∉xs ∧ Distinct xs := ha
    have nb := this.1
    simp only [cash,List.map_append,count_add,copies_pay,ih this.2]
    by_cases e : i=j
    · subst j
      cases axis <;> simp [forget,hi,nb]
    · by_cases p : j∈P <;> cases axis <;> simp [forget,p,e]

theorem free_cash (all : List T) (wV wH : T → Nat) (P : List T) (axis : Bool) :
    count (none,axis) ((cash wV wH all).map (forget P)) =
    total ((all.filter (fun i => decide (i∉P))).map (if axis then wV else wH)) := by
  induction all with
  | nil => simp [cash,count,total]
  | cons j xs ih =>
    simp only [cash,List.map_append,count_add,copies_pay,ih]
    by_cases p : j∈P <;> cases axis <;> simp [forget,p,List.filter,total]

theorem wallet (all : List T) (ha : Distinct all) (wV wH : T → Nat) :
    ∃ w : List (Full T), w.length = total (all.map wV) + total (all.map wH) ∧
      (∀ (P : List T) i (axis : Bool), i ∈ P → i ∈ all →
        count (some i,axis) (w.map (forget P)) = (if axis then wV i else wH i)) ∧
      (∀ (P : List T) (axis : Bool), count (none,axis) (w.map (forget P)) =
        total ((all.filter (fun i => decide (i ∉ P))).map (if axis then wV else wH))) := by
  refine ⟨cash wV wH all,length_cash all wV wH,?_,free_cash all wV wH⟩
  intro P i axis hp hi
  rw [tracked_cash all ha wV wH P i axis hp,if_pos hi]

end OptimalSearch
