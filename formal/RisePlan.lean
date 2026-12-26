-- SPDX-License-Identifier: MIT

-- 任意正有理升温表。所有时刻使用共同分母。第 0 项只用来写初始估计。
-- 取满足热端不等式的第一个整数分子为分界。
import RiseWeight
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp.Rise
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r i j d B I : Nat} {V U : List (Normal n)} {x y : Normal n}

structure Program (B : Nat) where
  a : Nat → Nat
  pos : ∀ i, 0<a i
  valid : ∀ i, a i≤B
  inc : ∀ i, a i≤a (i+1)

def Hot (n L B j : Nat) := B*B*L ≤ j*j*(2^26*n)
structure Cut (n L B j : Nat) : Prop where
  pos : 0<j
  large : Hot n L B j
  least : ∀ d<j, ¬Hot n L B d

theorem least {p : Nat → Prop} (k : Nat) (ok : ∃ v≤k, p v) : ∃ v, p v ∧ ∀ i<v, ¬p i := by
  induction k with
  | zero =>
    obtain ⟨v,l,h⟩ := ok
    exact ⟨v,h,fun i j => by omega⟩
  | succ k ih =>
    by_cases earlier : ∃ v≤k, p v
    · exact ih earlier
    obtain ⟨v,l,h⟩ := ok
    exact ⟨v,h,fun i j pass => earlier ⟨i,by omega,pass⟩⟩

theorem threshold (n L B : Nat) (pn : 0<n) (pl : 0<L) (pb : 0<B) :
    ∃ j, Cut n L B j := by
  let t := B*B*L
  have pos : 0<t := Nat.mul_pos (Nat.mul_pos pb pb) pl
  have yes : Hot n L B t :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ pos)
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) pn))
  obtain ⟨j,go,low⟩ := least (p:=Hot n L B) t ⟨t,Nat.le_refl _,yes⟩
  refine ⟨j,?_,go,low⟩
  rcases Nat.eq_zero_or_pos j with z|p
  · subst j
    simp only [Hot,Nat.zero_mul] at go
    exact (Nat.not_le_of_gt pos go).elim
  exact p

structure Starts (n E : Nat) (U : List (Normal n)) : Prop where
  nonzero : 0<E
  uniq : Distinct U
  good : ∀ x∈U, Filled n x
  home : ∀ x∈U, Bottom.ready x
  score_eq : ∀ x∈U, score n x=E

variable {E : Nat}

def mat (V : List (Normal n)) (A : Program B) : Schedule (Normal n) :=
  fun i => Heat.jump V (A.a i) (B-A.a i)

theorem total (h : FullSet V) (A : Program B) (i : Nat) :
    Row V (mat V A i) (4*B) := by
  have r := row h (A.a i) (B-A.a i)
  rw [Nat.add_sub_of_le (A.valid i)] at r
  exact r

def target (n : Nat) : Boundary (Normal n) := fun _ _ y => y=rowGoal n
def stop (A : Program B) (j : Nat) : Boundary (Normal n) :=
  fun i x y => y=rowGoal n ∨ A.a i<j ∧ Heat.C x y

def success (V : List (Normal n)) (A : Program B) (t : Nat) :=
  spend V (mat V A) (target n) (4*B) t

def share (V : List (Normal n)) (A : Program B) (j i : Nat) :=
  live V (mat V A) (stop A j) i

def whole (V U : List (Normal n)) (A : Program B) (j i : Nat) (y : Normal n) :=
  sum U (fun x => share V A j i x y)

def due (V U : List (Normal n)) (A : Program B) (j i : Nat) :=
  sum U (paid V (mat V A) (stop A j) i)

theorem next (V U : List (Normal n)) (A : Program B) (j i : Nat) (y : Normal n) :
    whole V U A j (i+1) y ≤ sum V (fun z => whole V U A j i z*mat V A (i+1) z y) := by
  unfold whole share
  simp only [←sum_mul]
  rw [sum_swap]
  exact sum_le (fun x _ => live_small V (mat V A) (stop A j) x y i)

theorem found {α : Type} {g : α → Nat} {l : List α} (pos : 0<sum l g) :
    ∃ z∈l, 0<g z := by
  apply Classical.byContradiction
  intro none
  have e : sum l g=0 := blank_sum (fun z m =>
    Nat.eq_zero_of_not_pos (fun p => none ⟨z,m,p⟩))
  omega

#print axioms threshold
#print axioms next

end
end Geo.Basin.Temp.Rise

