/-
SPDX-License-Identifier: MIT
在最短降分路上，空格第一次触及原错位牌的时刻不能提前也不能拖后。
此前恰好一直向上或向左，之后每一步严格降分。
-/
import TinyScore
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}


theorem potential_step (e : RealEdge n x y) : potential x.2≤potential y.2+1 := by
  have h := e.2.2.1
  unfold Adj at h
  unfold potential
  omega

theorem potential_walk (p : Walk (RealEdge n) x k y) : potential x.2≤potential y.2+k := by
  induction p with
  | root => exact Nat.le_refl _
  | snoc _ e ih => have := potential_step e;omega

theorem one_shift (p : Walk (RealEdge n) x k y) (full : potential x.2=potential y.2+k) :
    ∀ i, md (x.1 i) (y.1 i)≤1 ∧
      (x.1 i≠y.1 i → potential y.2<potential (y.1 i)) := by
  induction p with
  | root => intro i; simp [md]
  | @snoc k u v p edge ih =>
    have low := potential_walk p
    have one := potential_step edge

    intro i
    obtain ⟨dist,more⟩ := ih (by omega) i
    by_cases moved : u.1 i=v.2
    · have new := (slide edge moved).1
      have still : x.1 i=u.1 i := Classical.byContradiction fun ne => by
        have h := more ne
        rw [moved] at h
        omega
      rw [still,moved,new]
      have step := edge.2.2.1
      unfold Adj at step
      unfold md
      omega
    have same : v.1 i=u.1 i := by rw [edge.2.2.2.1];simp [scatter,moved]
    rw [same]
    exact ⟨dist,fun ne => by have := more ne;omega⟩

theorem touch (p : Walk (RealEdge n) (tiny n) k y) (moved : ¬untouched y) :
    ∃ u v i l r, Walk (RealEdge n) (tiny n) l u ∧ untouched u ∧
      RealEdge n u v ∧ (tiny n).1 i≠(rowGoal n).1 i ∧ u.1 i=v.2 ∧
      Walk (RealEdge n) v r y ∧ l+1+r=k := by
  induction p with
  | root => exact False.elim (moved (fun _ _ => rfl))
  | @snoc k u v p e ih =>
    by_cases quiet : untouched u
    · obtain ⟨i,hit⟩ := e.2.2.2.2
      have wrong : (tiny n).1 i≠(rowGoal n).1 i := by
        intro right
        apply moved
        intro j diff
        have ne : j≠i := by intro eq;subst j;contradiction
        exact ((slide e hit).2.1 _ ne).trans (quiet _ diff)
      exact ⟨u,v,i,k,0,p,quiet,e,wrong,hit,.root,rfl⟩
    obtain ⟨a,b,i,l,r,pre,ok,edge,off,hit,tail,len⟩ := ih quiet
    exact ⟨a,b,i,l,r+1,pre,ok,edge,off,hit,.snoc tail e,by omega⟩


theorem peak (size : 3≤n) (p : Walk (RealEdge n) (tiny n) (2*D n+1) y)
    (better : score n y<score n (tiny n)) :
    ∃ u v i, Walk (RealEdge n) (tiny n) (D n) u ∧
      potential (tiny n).2=potential u.2+D n ∧ potential u.2=4 ∧ untouched u ∧
      RealEdge n u v ∧ (tiny n).1 i≠(rowGoal n).1 i ∧ u.1 i=v.2 ∧
      score n u=score n v+1 ∧ Falls n v (D n) y := by
  have moved : ¬untouched y := by intro quiet; have := accounting quiet; omega
  obtain ⟨u,v,i,l,r,pre,ok,edge,diff,hit,tail,total⟩ := touch p moved
  have small : potential u.2≤4 := by
    have pos := edge.1.blank
    have whereAt := support n i diff
    have e := (ok i diff).symm.trans hit
    rw [e] at whereAt
    have adj := edge.2.2.1
    unfold InBoard at pos
    unfold Adj at adj
    unfold potential
    omega
  have start : potential (tiny n).2=D n+4 := by
    rw [corner size]
    simp only [rowGoal,potential,D]
    omega
  have dist := potential_walk pre
  have acc := accounting ok
  have mass := balance pre
  have deficit := deficit u (tiny n)
  have last : score n v≤score n y+r :=
    md_walk (clean_labels n) (complete_labels n) tail (rowGoal n)
  have unit := score_step edge
  have a : l=D n := by omega
  have b : r=D n := by omega
  subst l r
  exact ⟨u,v,i,pre,by omega,by omega,ok,edge,diff,hit,by omega,descent tail (by omega)⟩

#print axioms peak
#print axioms one_shift
end Geo.Basin.Tiny
