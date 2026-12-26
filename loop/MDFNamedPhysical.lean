-- SPDX-License-Identifier: MIT
-- 直接说明原始整数输入编成的按行数组有什么几何性质和最短距离。
import MDFMoreCost
namespace MDBudget.Named
open MDFlow MDVisit MDJoin Parking Belt.Reversed OptimalSearch
open PriorityBoard Match
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6000

variable {I J : Type} [DecidableEq I] [DecidableEq J]
def Physical (p : Puzzle) (X : Normal p.n) (extra : Nat) :=
  Belt.Solid p.n X ∧ Raster.Packed p.n X p.cells ∧
  X.2=(↑p.n,↑p.n) ∧
  (∀ i,Geo.weight (rowGoal p.n) X i≤2) ∧
  32*Geo.score p.n X≤p.n*p.n ∧ p.n*p.n≤66*Geo.score p.n X ∧
  Arrow.Moves p.n X p.steps (rowGoal p.n) ∧ p.steps.length=Geo.score p.n X+extra

theorem physical (F : MDFlow.Triple I J) (ds : List Arrow.Dir) (k : Nat)
    (p : Arrow.Moves (side (box F)) (start (box F)) ds (rowGoal (side (box F))))
    (q : ds.length=M (box F)+k) :
    Physical (puzzle F ds) (start (box F)) k := by
  dsimp only [Physical,puzzle]
  exact ⟨solid _,packed F,rfl,tiny _,(area F).1,(area F).2,p,q⟩

def Optimal (p : Puzzle) (X : Normal p.n) (k : Nat) :=
  Exact (RealEdge p.n) X (rowGoal p.n) k

variable (s : Form) (h : Well s)
theorem satisfiable : (source s h).triple.Sat ↔ ∃ x,Satisfies s x := by
  constructor
  · rintro ⟨w,d⟩
    have t := ((source s h).backward w d).1
    exact ⟨_,(direct s h _).mp t⟩
  rintro ⟨x,t⟩
  exact ⟨_,((source s h).forward x ((direct s h x).mpr t)).1⟩

theorem ordinary_statement (p : Puzzle) (e : (issue s false).val=some p) :
    ∃ X, Physical p X 2 ∧
      (Optimal p X (Geo.score p.n X) ↔ ∃ x,Satisfies s x) ∧
      (Optimal p X (Geo.score p.n X+2) ↔ ¬∃ x,Satisfies s x) := by
  have h : Well s := by
    apply Classical.byContradiction
    intro k
    rw [(reject s false k).1] at e
    contradiction
  let f := source s h
  have w : p=puzzle f.triple (spare f.triple) :=
    (Option.some.inj (e.symm.trans (accepted s false h).1)).trans (FromShort.display f false).1
  subst p
  dsimp only [Optimal,puzzle]
  obtain ⟨u,v,k,_,t⟩ := gap f.triple
  exact ⟨_,physical f.triple _ 2 u v,k.trans (satisfiable s h),
    t.trans (not_congr (satisfiable s h))⟩

theorem known_statement (p : Puzzle) (e : (issue s true).val=some p) :
    ∃ X, Physical p X 0 ∧ Optimal p X (Geo.score p.n X) ∧
      ((∃ ds,Arrow.Moves p.n X ds (rowGoal p.n) ∧ Optimal p X ds.length ∧ ds≠p.steps)
      ↔ ∃ x,Satisfies s x) := by
  have h : Well s := by
    apply Classical.byContradiction
    intro k
    rw [(reject s true k).1] at e
    contradiction
  let f := source s h
  have w : p=puzzle (Extra.add f.triple) (known f.triple) :=
    (Option.some.inj (e.symm.trans (accepted s true h).1)).trans (FromShort.display f true).1
  subst p
  dsimp only [Optimal,puzzle]
  obtain ⟨u,v,k,_⟩ := bonus_count f.triple
  refine ⟨_,physical (Extra.add f.triple) (known f.triple) 0 u.1 (v.trans (Nat.add_zero _).symm),
    path (box (Extra.add f.triple)) ⟨u.1,v⟩,?_⟩
  refine Iff.trans ?_ (k.trans (satisfiable s h))
  exact exists_congr (fun _ => and_assoc.symm)

#print axioms ordinary_statement
#print axioms known_statement
end MDBudget.Named
