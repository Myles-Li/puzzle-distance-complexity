/-
SPDX-License-Identifier: MIT
单拍先选空格上、下、左、右之一，各计一次。若方向越界或被拒绝，则仍停在原盘。
正面一律接受合法步，反面只接受评分下降的合法步。这里不使用迭代或平稳性。
-/
import HeatSlice
import BasinGreedy
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Heat
set_option maxHeartbeats 1400000
variable {n A B L mass h k j : Nat} {x y : Normal n} {ys : List (Normal n)}
  {f : Normal n → Nat}
variable {V : List (Normal n)} {a b : Nat}

def FullSet (V : List (Normal n)) := Distinct V ∧ ∀ y, y∈V ↔ Filled n y

theorem full_exists (n : Nat) : ∃ V : List (Normal n), FullSet V := all_filled n

theorem goal_in (h : FullSet V) (size : 5≤n) : rowGoal n∈V :=
  (h.2 _).2 (goal_full (by omega))

theorem goal_score (n : Nat) : score n (rowGoal n)=0 := zero_score n

noncomputable def allowed (x : Normal n) (coin : Bool) (y : Normal n) : Bool :=
  @decide (RealEdge n x y ∧ (coin=true ∨ score n y<score n x)) (Classical.propDecidable _)

noncomputable def accept (x : Normal n) (coin : Bool) (y : Normal n) := if allowed x coin y then 1 else 0

theorem allow_iff (x y : Normal n) (coin : Bool) :
    allowed x coin y=true ↔ RealEdge n x y ∧ (coin=true ∨ score n y<score n x) := by
  simp only [allowed,decide_eq_true_eq]

theorem edge_ne (e : RealEdge n x y) : x≠y := by
  intro f
  subst y
  have := no_flat e
  omega

theorem reject_self (x : Normal n) (coin : Bool) : accept x coin x=0 := by
  have no : ¬RealEdge n x x := fun e => edge_ne e rfl
  simp [accept,allow_iff,no]

theorem filter_count {X : Type} (l : List X) (p : X → Bool) :
    sum l (fun v => if p v then 1 else 0)=(l.filter p).length ∧
      (l.filter p).length≤l.length := by
  induction l with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons v l ih =>
    rw [sum,List.filter_cons,List.length_cons]
    split <;> simp only [List.length_cons,ih.1] <;> omega

theorem directions_four (x : Normal n) : (adjacent n x).length≤4 := by
  unfold adjacent Sliding.neighbors
  split
  · rw [List.length_map]
    exact (filter_count _ _).2
  exact Nat.zero_le _

theorem accepted_bound (d : Distinct V) (x : Normal n) (coin : Bool) :
    sum V (accept x coin) ≤ 4 := by
  rw [show sum V (accept x coin)=(V.filter (allowed x coin)).length from
    (filter_count V (allowed x coin)).1]
  apply Nat.le_trans _ (directions_four x)
  apply length_le (Ink.fresh_filter _ d)
  intro y m
  exact (standard_edges n _ _).2 (((allow_iff _ _ _).1 (List.mem_filter.mp m).2).1)

noncomputable def coeff (V : List (Normal n)) (x y : Normal n) (coin : Bool) : Nat :=
  if x=y then 4-sum V (accept x coin) else accept x coin y

noncomputable def jump (V : List (Normal n)) (a b : Nat) (x y : Normal n) :=
  coeff V x y true*a + coeff V x y false*b

theorem coefficient (V : List (Normal n)) (x y : Normal n) (coin : Bool) :
    coeff V x y coin=accept x coin y+
      (if x=y then 4-sum V (accept x coin) else 0) := by
  by_cases e : x=y
  · subst y;simp [coeff,reject_self]
  simp [coeff,e]

theorem mark_absent {X : Type} [DecidableEq X] {u : X} {l : List X}
    (away : u∉l) (v : Nat) :
    sum l (fun y => if u=y then v else 0)=0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ne : u≠x := fun e => away (by simp [e])
    rw [sum,if_neg ne,ih (fun h => away (List.mem_cons_of_mem _ h)),Nat.zero_add]

theorem mark_once {X : Type} [DecidableEq X] {u : X} {l : List X}
    (clean : Distinct l) (inside : u∈l) (v : Nat) :
    sum l (fun y => if u=y then v else 0)=v := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rw [sum]
    by_cases e : u=x
    · subst u;rw [if_pos rfl,mark_absent clean.1,Nat.add_zero]
    rw [if_neg e,Nat.zero_add,ih clean.2 ((List.mem_cons.mp inside).resolve_left e)]

theorem coeff_row (clean : Distinct V) (mx : x∈V) (coin : Bool) :
    sum V (fun y => coeff V x y coin)=4 := by
  have fun_eq : (fun y => coeff V x y coin)=fun y => accept x coin y+
      (if x=y then 4-sum V (accept x coin) else 0) := funext fun _ => coefficient _ _ _ _
  rw [fun_eq,sum_add,mark_once clean mx]
  exact Nat.add_sub_of_le (accepted_bound clean x coin)

theorem stochastic (h : FullSet V) (a b : Nat) (mx : x∈V) :
    sum V (jump V a b x)=4*(a+b) := by
  change sum V (fun y => coeff V x y true*a+coeff V x y false*b)=_
  rw [sum_add,sum_mul,sum_mul,coeff_row h.1 mx,coeff_row h.1 mx,Nat.mul_add]

#print axioms stochastic
end Geo.Basin.Heat

