-- SPDX-License-Identifier: MIT
-- 可逐盘逐轴选一组标签，仍保留其精确位置，只允许一对配平换位。该松弛已支配 Walking Distance。
import PayerWalking
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Axis
variable {n b r k a q L : Nat} {x y X Y u S : Normal n}
  {v w : List (Full (Number n))} {P : List (Number n)}
  {α : Number n} {d : Bool}

noncomputable def trial (n : Nat) (d : Bool) (P : List (Number n)) (x : Normal n) :=
  minimum (fun m => ∃ w,Replay n d P x w ∧ axisCount d w=m)

theorem trial_bound (exam : Exams n r x w) (small : P.length≤r) (d : Bool) :
    walking n d x≤trial n d P x ∧ trial n d P x≤axisCount d w := by
  obtain ⟨t,run,cnt⟩ := exam d P small
  have paid : ∃ s, Replay n d P x s ∧ axisCount d s=axisCount d w :=
    ⟨t,run,axis_same cnt d⟩
  refine ⟨?_,minimum_le paid⟩
  obtain ⟨s,route,size⟩ := (minimum_spec
    (P:=fun m => ∃ s,Replay n d P x s ∧ axisCount d s=m) ⟨_,paid⟩).1
  exact Nat.le_trans (minimum_le route.walk) (Nat.le_of_eq size)

abbrev Picks (n : Nat) := Normal n → Bool → List (Number n)

noncomputable def eachSide (n L : Nat) (x : Normal n) (d : Bool)
    (pick : Choices n) (guard : Picks n) :=
  max (axisScore n L (labels n) x (rowGoal n) d (pick x d))
      (L*trial n d (guard x d) x)

noncomputable def mixture (n L : Nat) (plan : Plans n) (pick : Choices n)
    (guard : Picks n) (x : Normal n) :=
  max (estimate n L plan x)
    (eachSide n L x true pick guard+eachSide n L x false pick guard)

theorem eachSide_le (hb : 2≤b) (pick : Choices n) (guard : Picks n)
    (side : ∀ x d, AxisPrice (pick x d) d b L) (small : ∀ x d,(guard x d).length≤r)
    (cover : Covers project (rule n) b x (rowGoal n) w)
    (inv : AxisOK (inversions n (labels n) (rowGoal n)) (n-1) x w)
    (exam : Exams n r x w) (d : Bool) :
    eachSide n L x d pick guard≤L*axisCount d w := by
  have lc := Nat.mul_le_mul_left L (linear_paid cover hb (clean_labels n) d)
  have inversions := Nat.mul_le_mul_left L (minimum_le
    (P:=fun k => inversions n (labels n) (rowGoal n) d x ≤ (n-1)*k) (inv d))
  have priced := axis_price d (side x d) cover
  have wd := Nat.mul_le_mul_left L (trial_bound exam (small x d) d).2
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨lc,Nat.max_le.mpr ⟨inversions,priced⟩⟩,wd⟩

theorem mixture_check (hb : 2≤b) (plan : Plans n) (pick : Choices n) (guard : Picks n)
    (pay : ∀ x,Allocated (plan x) b L) (side : ∀ x d,AxisPrice (pick x d) d b L)
    (small : ∀ x d,(guard x d).length≤r) : Checkable n b r L (mixture n L plan pick guard) := by
  have plain := ((Supported.groups (estimate_ok plan pay (fun _ _ _ => trivial))).reinforced).all r
  have le (x k) (ok : Permitted n b r x k) : mixture n L plan pick guard x≤L*k := by
    refine Nat.max_le.mpr ⟨plain.2 x k ok,?_⟩
    obtain ⟨_,w,rfl,cover,inv,exam⟩ := ok
    rw [←both_axes w,Nat.mul_add]
    have bound := eachSide_le hb pick guard side small cover inv exam
    exact Nat.add_le_add (bound true) (bound false)
  refine ⟨?_,le⟩
  intro x diff e
  have p : Walk (RealEdge n) x 1 (rowGoal n) := .snoc .root e
  have upper := le x 1 (paid_walk p b r)
  rw [Nat.mul_one] at upper
  exact Nat.le_antisymm upper (Nat.le_trans (Nat.le_of_eq (plain.1 x diff e).symm) (Nat.le_max_left _ _))

theorem mixture_eq (ok : Permitted n b r x (score n x))
    (hb : 2≤b) (plan : Plans n) (pick : Choices n) (guard : Picks n)
    (pay : ∀ x,Allocated (plan x) b L) (side : ∀ x d,AxisPrice (pick x d) d b L)
    (small : ∀ x d,(guard x d).length≤r) :
    mixture n L plan pick guard x=L*score n x :=
  Nat.le_antisymm ((mixture_check hb plan pick guard pay side small).2 x _ ok)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))

#print axioms trial_bound
#print axioms eachSide_le
#print axioms mixture_check
#print axioms mixture_eq
-- MARKER
end Geo.Axis
