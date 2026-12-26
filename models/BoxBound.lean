/- SPDX-License-Identifier: MIT
   有限长方形的注入计数，及统一预算求和需要的列表恒等式。-/
import JointPark
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1800000
variable {T : Type} {n : Int} {s t u : Board T} {z w y : Pos}
variable {v v' h h' : Cost T} {a b : Nat}

theorem filt_mem {f : T → Bool} {i : T} {xs : List T} :
    i∈xs.filter f → i∈xs ∧ f i=true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases eq : f x=true
    · simp only [List.filter,eq,↓reduceIte,List.mem_cons]
      rintro (he|mem)
      · subst i; simp [eq]
      · exact ⟨Or.inr (ih mem).1,(ih mem).2⟩
    · simp [List.filter,eq]
      intro he
      exact ⟨Or.inr (ih he).1,(ih he).2⟩

theorem filt_distinct (f : T → Bool) {xs : List T} (dx : Distinct xs) :
    Distinct (xs.filter f) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    have hx : x∉xs ∧ Distinct xs := dx
    by_cases eq : f x=true
    · simp [List.filter,eq,Distinct]
      exact ⟨fun h => hx.1 (filt_mem h).1,ih hx.2⟩
    · simpa [List.filter,eq] using ih hx.2

theorem capacity (xs : List T) (dx : Distinct xs) (f : T → Int) (m : Int)
    (size : 0≤m) (range : ∀ i, i∈xs → 0≤f i ∧ f i<m)
    (inj : ∀ i, i∈xs → ∀ j, j∈xs → f i=f j → i=j) :
    (xs.length:Int)≤m := by
  induction xs generalizing f m with
  | nil => exact size
  | cons x xs ih =>
    have hx : x∉xs ∧ Distinct xs := dx
    have fx := range x (by simp)
    let g (j : T) := if f j < f x then f j else f j-1
    have data (i) (hi : i∈xs) : 0≤f i ∧ f i<m ∧ f i≠f x := by
      have hit := List.mem_cons_of_mem x hi
      have inside := range i hit
      refine ⟨inside.1,inside.2,?_⟩
      intro he
      have eq := inj _ hit x (by simp) he
      subst i; exact hx.1 hi
    have less := ih hx.2 g (m-1) (by omega) (by
      intro i hi; have := data i hi
      dsimp [g]; split <;> omega) (by
      intro i hi j hj he
      apply inj i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)
      have di := data _ hi
      have dj := data _ hj
      dsimp only [g] at he
      split at he <;> split at he <;> omega)
    rw [List.length_cons]; omega

def code (o : Pos) (width : Int) (x : Pos) : Int :=
  (x.1-o.1)*width + (x.2-o.2)

def rectangle (o : Pos) (height width : Int) (x : Pos) :=
  o.1≤x.1 ∧ x.1<o.1+height ∧ o.2≤x.2 ∧ x.2<o.2+width

theorem code_order {o x y : Pos} {width height : Int}
    (pw : 0≤width) (inX : rectangle o height width x)
    (inY : rectangle o height width y) (lt : x.1 < y.1) :
    code o width x < code o width y := by
  have eq := Int.mul_le_mul_of_nonneg_right
    (show x.1-o.1+1 ≤ y.1-o.1 by omega) pw
  rw [Int.add_mul,Int.one_mul] at eq
  unfold rectangle at inX inY
  unfold code; omega

theorem bound_rect {o : Pos} {height width : Int}
    (ph : 0≤height) (pw : 0≤width)
    (ok : Proper n s z) (xs : List T) (dx : Distinct xs) (f : T → Bool)
    (inside : ∀ i, f i=true → rectangle o height width (s i)) :
    ((xs.filter f).length:Int) ≤ height*width := by
  refine capacity _ (filt_distinct f dx) (fun i => code o width (s i)) _
    (Int.mul_nonneg ph pw) ?_ ?_
  · intro i hi
    have range := inside i (filt_mem hi).2
    unfold rectangle at range
    have top := Int.mul_le_mul_of_nonneg_right
      (show (s i).1-o.1+1≤height by omega) pw
    rw [Int.add_mul,Int.one_mul] at top
    have bot := Int.mul_nonneg (show 0≤(s i).1-o.1 by omega) pw
    dsimp only [code]; omega
  · intro i hi j hj eq
    dsimp only at eq
    have ri := inside i (filt_mem hi).2
    have rj := inside j (filt_mem hj).2
    have same : (s i).1=(s j).1 := by
      by_cases lt : (s i).1 < (s j).1
      · have := code_order pw ri rj lt; omega
      · by_cases gt : (s j).1 < (s i).1
        · have := code_order pw rj ri gt; omega
        · omega
    apply ok.unique
    apply Prod.ext same
    unfold code at eq; rw [same] at eq; omega

#print axioms bound_rect
end Parking
