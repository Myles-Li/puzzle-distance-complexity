/-
SPDX-License-Identifier: MIT
三循环盘的所有最短降分终点。第一张错位牌必须进 (2,2)，第二张必从 (1,1)
来到 (1,2)。其后直至解完，空格只可能向右或向下。
-/
import TinyResult
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

theorem peel (p : Falls n x (k+1) y) :
    ∃ u, RealEdge n x u ∧ score n x=score n u+1 ∧ Falls n u k y := by
  have path := reverse_path p.path.1
  have cost := p.path.2
  cases path with
  | @snoc _ u v pre e =>
    have rest := reverse_path pre
    have low := md_walk (clean_labels n) (complete_labels n) rest (rowGoal n)
    have step := score_step (edge_rev e)
    unfold score at *
    exact ⟨u,edge_rev e,by omega,descent rest (by unfold score; omega)⟩

theorem force (e : RealEdge n x y) (gain : score n x=score n y+1)
    (u : light x) (home : (rowGoal n).1 i=x.2) : x.1 i=y.2 := by
  obtain ⟨j,hit⟩ := e.2.2.2.2
  obtain ⟨land,_,bill⟩ := slide e hit
  have := u j
  have right : y.1 j=(rowGoal n).1 j := Classical.byContradiction fun ne => by
    have := wrong ne
    omega
  have pos : 0<n := by have b := e.1.blank;unfold InBoard at b;omega
  have same := (goal_full pos).1.unique i j (home.trans (land.symm.trans right))
  exact same.symm ▸ hit

theorem hit_profile (big : 3≤n) (path : Walk (RealEdge n) (tiny n) (D n) x)
    (eq : potential (tiny n).2=potential x.2+D n) (at4 : potential x.2=4)
    (still : untouched x) (edge : RealEdge n x y)
    (off : (tiny n).1 i≠(rowGoal n).1 i) (hit : x.1 i=y.2)
    (gain : score n x=score n y+1) :
    x.2=(2,2) ∧ y.2=(1,2) ∧ light y ∧
      ∀ j, (rowGoal n).1 j=(1,2) → y.1 j=(1,1) := by
  obtain ⟨land,rest,balance⟩ := slide edge hit
  obtain ⟨bound,close,heavy⟩ := profile i off
  have before : wt x i=wt (tiny n) i := by rw [wt,wt,weight,weight,still _ off]
  have after : 0<wt y i := by
    apply wrong
    rw [land]
    intro e
    rw [e] at at4
    omega
  have home := heavy (by omega)
  have was : (tiny n).1 i=(1,2) := by rw [arrange]; simp only [image,home];decide
  have now : y.2=(1,2) := hit.symm.trans ((still _ off).trans was)
  have dist : wt y i=1 := by omega
  have center : x.2=(2,2) := by
    have a := edge.2.2.1
    have g := edge.1.blank
    rw [now] at a
    rw [wt,weight,home,land] at dist
    simp only [potential,InBoard,Adj,md] at at4 g a dist
    exact Prod.ext (by omega) (by omega)
  refine ⟨center,now,?_,?_⟩
  · intro j
    by_cases same : j=i
    · subst j;omega
    rw [wt,weight,rest _ same]
    by_cases right : (tiny n).1 j=(rowGoal n).1 j
    · rw [←right]
      exact (one_shift path eq j).1
    rw [still _ right]
    exact Nat.le_of_not_lt fun high =>
      same ((goal_full (by omega)).1.unique _ _ (((profile j right).2.2 high).trans home.symm))
  intro j target
  have ne : j≠i := by intro h;subst j;rw [target] at home;contradiction
  have old : (tiny n).1 j=(1,1) := by rw [arrange];simp only [image,target];decide
  have diff : (tiny n).1 j≠(rowGoal n).1 j := by rw [old,target]; decide
  exact (rest _ ne).trans ((still _ diff).trans old)

#print axioms hit_profile
end Geo.Basin.Tiny
