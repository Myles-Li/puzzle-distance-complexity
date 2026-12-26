-- SPDX-License-Identifier: MIT
-- 逐牌峰值和矩形约束只使用中间段实际消费，不把整圈路费计入半径。
import PadMiddleLog
open ClearRows Parking OptimalSearch Belt.Reversed
open OptimalSearch.Sliding.Hard (Filled advance)
namespace MDPad
set_option maxHeartbeats 1400000
variable {n t k j s u : Nat} {X : Normal n} {l L : List (Number n)}
  {U V A B : Normal (n+t)} {i d : Number n}

theorem Invoice.peak (p : Invoice U s V l u) (i : Number n) :
    fee n t V i≤fee n t U i+l.length := by
  induction p with
  | root => simp
  | @good _ A B _ _ j _ e h _ ih =>
    by_cases same : i=j
    · subst i; omega
    rw [fee_still e h same]; exact ih
  | @bad _ A B _ _ j _ e h _ ih =>
    rw [List.length_cons]
    by_cases same : i=j
    · subst i; omega
    rw [fee_still e h same]; omega
  | other _ e h o ih =>
    rw [fee_other e h o]; exact ih

theorem Invoice.line (p : Invoice U s V l u) (i : Number n) (off : i∉l) :
    Geo.md (U.1 (lift t i)) (V.1 (lift t i))+fee n t V i=fee n t U i := by
  induction p with
  | root => simp [Geo.md]
  | @good _ A B _ _ j _ e hit dec ih =>
    have prev := ih off
    by_cases same : i=j
    · subst j
      have move := log_shift e hit (U.1 (lift t i))
      have tri := log_triangle (U.1 (lift t i)) (B.1 (lift t i)) (cell (n+t) (lift t i))
      have swap : Geo.md (U.1 (lift t i)) (cell (n+t) (lift t i))=fee n t U i := by
        rw [fee_lift]
        simp only [Geo.weight,rowGoal,Geo.md]
        omega
      rw [swap] at tri
      change _≤_+Geo.weight (rowGoal (n+t)) B (lift t i) at tri
      rw [←fee_lift] at tri
      omega
    rw [log_still e hit (mt (lift_inj _ _) same),fee_still e hit same]
    exact prev
  | @bad _ A B _ _ j _ e hit _ ih =>
    rw [List.mem_cons,not_or] at off
    rw [log_still e hit (mt (lift_inj _ _) off.1),fee_still e hit off.1]
    exact ih off.2
  | other _ e h o ih =>
    rw [log_still e h (alone o i),fee_other e h o]
    exact ih off

theorem Invoice.abroad (p : Invoice U s V l u) {j : Number (n+t)} (o : ¬Regular n t j) :
    Geo.md (U.1 j) (V.1 j)≤u := by
  induction p with
  | root => simp [Geo.md]
  | good _ e h _ ih | bad _ e h _ ih =>
    rw [log_still e h (Ne.symm (alone o _))]; exact ih
  | @other _ A B _ _ d _ e h _ ih =>
    by_cases eq : j=d
    · subst d
      have m := log_shift e h (U.1 j)
      omega
    rw [log_still e h eq]; omega

theorem offshore (ok : Filled n X) (blank : X.2=corner n) (first : Copy X U)
    (start : Filled (n+t) U) {j : Number (n+t)} (o : ¬Regular n t j) :
    ¬Slot n (down t (U.1 j)) := by
  intro h
  obtain ⟨i,d⟩ := ok.2 _ h.1 (by rw [blank]; exact h.2)
  have hit := first i
  rw [d,up_down] at hit
  exact alone o i (start.1.unique _ _ hit)

structure Rooted (X : Normal n) (t : Nat) (U : Normal (n+t)) : Prop where
  full : Filled n X
  blank : X.2=corner n
  first : Copy X U
  start : Filled (n+t) U
  small : ∀ i, Geo.weight (rowGoal n) X i≤2

theorem md_mirror (x y : Pos) : Geo.md x y=Geo.md y x := by unfold Geo.md; omega

theorem md_shift (t : Nat) (x y : Pos) : Geo.md (up t x) y=Geo.md x (down t y) := by
  simp only [Geo.md,up,down]; omega

theorem Invoice.here (first : Rooted X t U) (p : Invoice U s V l u)
    (cut : ∀ i, i∉L → i∉l) (cost : l.length≤k) (out : u≤2*k) :
    Here X t k L V := by
  constructor
  · intro i
    have q := p.peak i
    have h : fee n t U i≤2 := by
      unfold fee Geo.weight
      rw [copy_crop first.first]
      exact first.small i
    change fee n t V i≤_
    omega
  · intro i ne
    have z := p.line i (cut i ne)
    rw [first.first i,md_shift] at z
    unfold fee Geo.weight at z
    rw [copy_crop first.first] at z
    rw [md_mirror (X.1 i) (cell n i),md_mirror _ (cell n i)]
    exact z
  intro j h
  refine ⟨_,offshore first.full first.blank first.first first.start h,?_⟩
  have a := p.abroad h
  rw [md_mirror,←md_shift,up_down]
  exact Nat.le_trans a out

#print axioms Invoice.here
end MDPad

