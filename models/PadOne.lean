-- SPDX-License-Identifier: MIT
-- 与每牌位移二的困难性相邻的易判定情形。初末空格重合，位移至多一。
import PadSlope
open ClearRows Parking OptimalSearch Belt.Reversed
open OptimalSearch.Sliding.Hard (Filled)
namespace MDPad
set_option maxHeartbeats 800000
variable {n k : Nat} {X Y : Normal n}

theorem tiny_start (blank : X.2=corner n) (tiny : ∀ i, Geo.weight (rowGoal n) X i≤1)
    (e : RealEdge n X Y) : Geo.score n X≤Geo.score n Y := by
  obtain ⟨ok,_,_,move,i,hit⟩ := e
  let F := Geo.weight (rowGoal n) X
  let G := Geo.weight (rowGoal n) Y
  have book := Belt.transfer F G (Geo.labels n) (Geo.clean_labels n) i
    (Geo.complete_labels n i) (by
      intro j ne
      have away : X.1 j≠Y.2 := fun h => ne (ok.unique _ _ (h.trans hit.symm))
      simp only [F,G,Geo.weight,move,scatter,if_neg away])
  have bound : F i≤1 := tiny i
  have positive : 0<G i := by
    have goal : cell n i≠corner n := (cell_inside _ _).2
    by_cases h : 0<G i
    · exact h
    exfalso
    apply goal
    simp [G,Geo.weight,rowGoal,move,scatter,hit,blank,Geo.md] at h
    apply Prod.ext <;> omega
  change total ((Geo.labels n).map F)≤total ((Geo.labels n).map G)
  omega

theorem tiny (blank : X.2=corner n) (small : ∀ i, Geo.weight (rowGoal n) X i≤1) :
    Walk (RealEdge n) X (Geo.score n X) (rowGoal n) ↔ X=rowGoal n := by
  constructor
  · intro w
    generalize h : Geo.score n X=k at w
    cases k with
    | zero => cases w; rfl
    | succ k =>
      obtain ⟨Y,p,q⟩ := split (a:=1) (b:=k) w (by omega)
      cases p with
      | snoc r e =>
        cases r
        have a := tiny_start blank small e
        have b := Geo.score_le q
        omega
  intro h
  subst X
  rw [Geo.zero_score]
  exact .root

theorem displayed (w : Walk (RealEdge n) X (Geo.score n X+2) (rowGoal n)) :
    Exact (RealEdge n) X (rowGoal n) (Geo.score n X+2) ↔
      ¬ Walk (RealEdge n) X (Geo.score n X) (rowGoal n) := by
  constructor
  · intro e h
    have a := e.2 _ h; omega
  intro h
  refine ⟨w,?_⟩
  intro k p
  obtain ⟨j,e⟩ := parity p
  rw [Geo.zero_score] at e
  by_cases same : k=Geo.score n X
  · rw [same] at p
    exact (h p).elim
  omega

#print axioms tiny
#print axioms displayed
end MDPad
