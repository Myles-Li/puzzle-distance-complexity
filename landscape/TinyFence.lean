/-
SPDX-License-Identifier: MIT
三循环最短路必经的第一处转折。沿途先有 D 步不能触及角上的三张牌。
只要还没动这三张牌，解完至少还需 D+4 步。
-/
import TinyPascal
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Breadth
variable {u v w : Normal n}

theorem break_at (p : Walk (RealEdge n) x (k+l) y) :
    ∃ u, Walk (RealEdge n) x k u ∧ Walk (RealEdge n) u l y := by
  induction l generalizing y with
  | zero => exact ⟨y,p,.root⟩
  | succ l ih =>
    rw [←Nat.add_assoc] at p
    cases p with
    | snoc q e =>
      obtain ⟨u,a,b⟩ := ih q
      exact ⟨u,a,.snoc b e⟩

theorem ahead (p : Walk (RealEdge n) x (k+1) y) :
    ∃ u, RealEdge n x u ∧ Walk (RealEdge n) u k y := by
  have back := reverse_path p
  cases back with
  | snoc q e => exact ⟨_,edge_rev e,reverse_path q⟩

theorem intact (size : 3≤n) (p : Walk (RealEdge n) (tiny n) k y) (limit : k≤D n) :
    untouched y := by
  induction p with
  | root => exact fun _ _ => rfl
  | @snoc k u y p e ih =>
    have quiet := ih (by omega)
    intro i off
    have low := potential_walk (Walk.snoc p e)
    have small := support n i off
    have keep := quiet i off
    have spot := e.2.1
    rw [corner size] at low
    have away : u.1 i≠y.2 := by
      intro h
      rw [←keep,h] at small
      simp only [InBoard,D,potential,rowGoal] at low limit spot
      omega
    rw [e.2.2.2.1,scatter,if_neg away]
    exact keep

theorem direct (size : 3≤n) (p : Walk (RealEdge n) (tiny n) k x) (quiet : untouched x)
    (e : RealEdge n x y) (moved : ¬untouched y) :
    (∃ i, (tiny n).1 i≠(rowGoal n).1 i ∧ x.1 i=y.2) ∧
      potential x.2≤4 ∧ D n+4≤score n x := by
  obtain ⟨i,hit⟩ := e.2.2.2.2
  have off : (tiny n).1 i≠(rowGoal n).1 i := by
    intro same
    apply moved
    intro j wrong
    have ne : j≠i := by intro eq;subst j;contradiction
    exact ((slide e hit).2.1 _ ne).trans (quiet _ wrong)
  have small := support n i off
  rw [←quiet i off,hit] at small
  have pos := e.1.blank
  have target := e.2.1
  have step := e.2.2.1
  have bound : potential x.2≤4 := by
    simp only [Adj,potential,InBoard] at pos target step ⊢
    omega
  have total := balance p
  have acc := accounting quiet
  have diff := deficit x (tiny n)
  rw [four size] at acc
  rw [corner size] at total
  simp only [rowGoal,potential] at total bound
  exact ⟨⟨i,off,hit⟩,bound,by unfold D;omega⟩

theorem delay (size : 3≤n) (p : Walk (RealEdge n) (tiny n) k x) (quiet : untouched x)
    (q : Walk (RealEdge n) x l (rowGoal n)) : D n+4≤l := by
  induction l generalizing k x with
  | zero =>
    cases q
    have a := accounting quiet
    rw [zero_score,four size] at a
    omega
  | succ l ih =>
    obtain ⟨u,e,tail⟩ := ahead q
    by_cases same : untouched u
    · have := ih (.snoc p e) same tail
      omega
    exact Nat.le_trans (direct size p quiet e same).2.2 (score_le q)

theorem launch (size : 3≤n) (p : Walk (RealEdge n) (tiny n) (D n) x)
    (e : RealEdge n x y) (q : Walk (RealEdge n) y (D n+3) (rowGoal n)) :
    x.2=(2,2) ∧ y.2=(1,2) ∧ light y ∧
      (∀ j, (rowGoal n).1 j=(1,2) → y.1 j=(1,1)) ∧
      score n x=D n+4 ∧ score n y=D n+3 := by
  have ok := intact size p (Nat.le_refl _)
  have changed : ¬untouched y := fun h => by have := delay size (.snoc p e) h q;omega
  obtain ⟨⟨i,off,hit⟩,low,high⟩ := direct size p ok e changed
  have d := potential_walk p
  have a : potential (tiny n).2=D n+4 := by
    rw [corner size]
    simp only [rowGoal,potential,D]
    omega
  have rest := score_le q
  have change := delta e
  obtain ⟨center,next,one,land⟩ := hit_profile size p (by omega) (by omega) ok e off hit (by omega)
  exact ⟨center,next,one,land,by omega,by omega⟩

#print axioms launch
end Geo.Basin.Tiny
