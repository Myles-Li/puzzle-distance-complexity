-- SPDX-License-Identifier: MIT

-- 在冷阶段按首次越界的盘面求和，在热阶段只向目标收取首次命中的费用。
import RiseHeld
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp.Rise
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r i j d B I : Nat} {V U : List (Normal n)} {x y : Normal n}
variable {A : Program B} {E s : Nat}

theorem chill_point (h : FullSet V) (st : Starts n E U)
    (low : A.a i<j) (mx : x∈U) (my : y∈V) (board : Heat.C x y) :
    share V A j i x y * B^(displacement n x y) ≤
      (4*B)^i*(A.a i)^(displacement n x y) := by
  have cap := dominate h st A j i y my
  have eq := board.2.2.2
  rw [st.score_eq _ mx] at eq
  rw [eq,Nat.min_eq_left (Nat.le_of_lt low),Nat.pow_add,Nat.pow_add] at cap
  have den : 0<B := Nat.lt_of_lt_of_le (A.pos i) (A.valid i)
  apply right_cut _ (show 0<B^E*(A.a i)^E from
    Nat.mul_pos (Nat.pow_pos den) (Nat.pow_pos (A.pos i)))
  have pp : share V A j i x y ≤ whole V U A j i y := sum_above mx (fun x => share V A j i x y)
  calc
    _ ≤ whole V U A j i y *B^(displacement n x y)*(B^E*(A.a i)^E) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ pp)
    _ = whole V U A j i y*(B^E*B^(displacement n x y))*(A.a i)^E := by ac_rfl
    _ ≤ _ := cap
    _ = _ := by ac_rfl

theorem only {α : Type} (l : List α) (f : α → Nat) (p : α → Prop) :
    sum l (fun y => if p y then f y else 0) =
      sum (l.filter (fun y => decide (p y))) f := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.filter_cons,sum,ih]
    by_cases m : p y <;> simp [m,sum]

theorem chill_price (h : FullSet V) (st : Starts n E U)
    (low : A.a i<j) (mx : x∈U) :
    paid V (mat V A) (stop A j) i x =
      sum (V.filter (fun y => decide (Heat.C x y))) (share V A j i x) := by
  rw [←only V (share V A j i x) (Heat.C x)]
  apply same_sum
  intro y my
  change (if stop A j i x y then share V A j i x y else 0)=_
  by_cases cross : Heat.C x y
  · rw [if_pos (show stop A j i x y from .inr ⟨low,cross⟩), if_pos cross]
  rw [if_neg cross]
  split
  · rename_i s
    rcases Nat.eq_zero_or_pos (share V A j i x y) with e|p
    · exact e
    have pos : 0<score n x := by rw [st.score_eq x mx]; exact st.nonzero
    have ne := Heat.held_ne_score (st.home x mx) pos
      (held h (st.good x mx) (st.home x mx) low my p)
    exact (cross ((Or.resolve_left s ne).2)).elim
  rfl

theorem chill_budget (h : FullSet V) (st : Starts n E U)
    (wide : 128≤L) (lo : 2^L≤n) (hi : n<2^(L+1))
    (cut : Cut n L B j) (low : A.a i<j) :
    due V U A j i * 2^(n*L/16) ≤ U.length*(4*B)^i := by
  rw [due,←sum_mul,←sum_const]
  apply sum_le
  intro x mx
  rw [chill_price h st low mx]
  let Y := V.filter (fun y => decide (Heat.C x y))
  have mem (y) : y∈Y ↔ y∈V ∧ Heat.C x y := member (V:=V) (p:=Heat.C x)
  have den := Nat.lt_of_lt_of_le (A.pos i) (A.valid i)
  have chill := Nat.le_of_not_ge (cut.least _ low)
  exact Heat.cold_sum (f:=share V A j i x) (st.good x mx) den chill wide lo hi
    (precise V (Heat.C x) h.1) (fun y m => ((mem y).mp m).2)
    (fun y m => chill_point h st low mx ((mem y).mp m).1 ((mem y).mp m).2)

theorem hot_price (h : FullSet V) (big : 5≤n) (warm : j≤A.a i) :
    due V U A j i = whole V U A j i (rowGoal n) := by
  apply same_sum
  intro x _
  have e : (fun y => if stop A j i x y then live V (mat V A) (stop A j) i x y else 0) =
      (fun y => unit (rowGoal n) y * share V A j i x y) := by
    funext y
    simp [stop,Nat.not_lt_of_ge warm,unit,share,eq_comm]
    split <;> simp
  rw [paid,e,one_hit h.1 (Heat.goal_in h big)]

theorem hot_budget (h : FullSet V) (big : 5≤n) (st : Starts n E U)
    (warm : j≤A.a i) : due V U A j i * j^E ≤ (4*B)^i * B^E := by
  rw [hot_price h big warm]
  have cap := dominate h st A j i _ (Heat.goal_in h big)
  rw [Heat.goal_score,Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.mul_one,
     Nat.min_eq_right warm] at cap
  exact cap

#print axioms chill_budget
#print axioms hot_budget

end
end Geo.Basin.Temp.Rise

