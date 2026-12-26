-- SPDX-License-Identifier: MIT
-- 两个布尔坐标，三种关系。若混合格非空，对角的每个顶点至多两步可达。
import TileEnds
namespace TileNet.Ends
open Physical TileCharge PuzzleLogic Plateau Separation Tie
variable {n : Nat} {β : Pos n} {A : Board n} {w u v : List (Pos n)}

def SamePair (β : Pos n) (w u : List (Pos n)) :=
  front β w=front β u ∧ back β w=back β u

def Opposite (β : Pos n) (w u : List (Pos n)) :=
  front β w≠front β u ∧ back β w≠back β u

def Mixed (β : Pos n) (w u : List (Pos n)) :=
  (front β w=front β u ∧ back β w≠back β u) ∨
  (front β w≠front β u ∧ back β w=back β u)

def Crossing (β : Pos n) (A : Board n) (w : List (Pos n)) :=
  ∃ u, Optimal (ordinary β) A u ∧ Mixed β w u

theorem third {a b c : Bool} (x : a≠b) (y : a≠c) : b=c := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

theorem remaining (different : ¬Mixed β w u)
    (step : front β w=front β u ∨ back β w=back β u) : SamePair β w u := by
  rcases step with eq|eq
  · exact ⟨eq,Classical.byContradiction (fun h => different (.inl ⟨eq,h⟩))⟩
  exact ⟨Classical.byContradiction (fun h => different (.inr ⟨h,eq⟩)),eq⟩

theorem distance_two (c : Corner β) (b : A β=β) (pos : 0<w.length)
    (start : Optimal (ordinary β) A w) (last : Optimal (ordinary β) A u)
    (other : Opposite β w u) (cross : Crossing β A w) :
    ∃ v, Optimal (ordinary β) A v ∧ Edge β w v ∧ Edge β v u := by
  obtain ⟨v,ok,mix⟩ := cross
  have e := length_eq start ok
  refine ⟨v,ok,(contacts c b start ok pos).mpr ?_,(contacts c b ok last (by omega)).mpr ?_⟩
  · exact mix.elim (fun h => .inl h.1) (fun h => .inr h.2)
  exact mix.elim (fun h => .inr (third h.2 other.2)) (fun h => .inl (third h.1 other.1))

theorem connected_iff (c : Corner β) (b : A β=β) (pos : 0<w.length)
    (start : Optimal (ordinary β) A w) (last : Optimal (ordinary β) A u) :
    Connected β A w u ↔ Edge β w u ∨ Crossing β A w := by
  constructor
  · intro trail
    by_cases cross : Crossing β A w
    · exact .inr cross
    have all : SamePair β w u := by
      refine Plateau.Reach.invariant trail (SamePair β w) ⟨rfl,rfl⟩ ?_
      intro a t ok fin step same
      have size := length_eq start ok
      have hit := (contacts c b ok fin (by omega)).mp step
      exact remaining (fun h => cross ⟨_,fin,h⟩)
        (hit.imp (Eq.trans same.1) (Eq.trans same.2))
    exact .inl ((contacts c b start last pos).mpr (.inl all.1))
  rintro (edge|cross)
  · exact Plateau.Reach.next (.base start) last edge
  by_cases edge : Edge β w u
  · exact Plateau.Reach.next (.base start) last edge
  have opposite : Opposite β w u :=
    ⟨fun e => edge ((contacts c b start last pos).mpr (.inl e)),
     fun e => edge ((contacts c b start last pos).mpr (.inr e))⟩
  obtain ⟨v,h,f,t⟩ := distance_two c b pos start last opposite cross
  exact Plateau.Reach.next (.next (.base start) h f) last t

#print axioms distance_two
#print axioms connected_iff
end TileNet.Ends


