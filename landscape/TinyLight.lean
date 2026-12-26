/-
SPDX-License-Identifier: MIT
初始只有目标为 (2,1) 的牌相差两格。在首次触及错位牌的那一步必须严格降分，
而空格还在原错位区域以外，故恰好只能动这张牌。之后每张牌都至多离家一格。
-/
import TinyTouch
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}


theorem profile (i : Number n) (off : (tiny n).1 i≠(rowGoal n).1 i) :
    wt (tiny n) i≤2 ∧ potential ((rowGoal n).1 i)≤3 ∧
      (1<wt (tiny n) i → (rowGoal n).1 i=(2,1)) := by
  unfold wt weight
  rw [arrange] at off ⊢
  by_cases a : (rowGoal n).1 i=(2,1)
  · simp only [image,a]; decide
  by_cases b : (rowGoal n).1 i=(1,1)
  · simp only [image,b]; decide
  by_cases c : (rowGoal n).1 i=(1,2)
  · simp only [image,c]; decide
  exact False.elim (off (by simp [image,swap,a,b,c]))

theorem improvement (size : 3≤n) (p : Walk (RealEdge n) (tiny n) (2*D n+1) y)
    (better : score n y<score n (tiny n)) : light y := by
  obtain ⟨u,v,i,approach,eq,at4,still,edge,off,hit,gain,tail⟩ := peak size p better
  obtain ⟨land,rest,balance⟩ := slide edge hit
  obtain ⟨bound,close,heavy⟩ := profile i off
  have before : wt u i=wt (tiny n) i := by rw [wt,wt,weight,weight,still _ off]
  have after : 0<wt v i := by
    apply wrong
    rw [land]
    intro e
    rw [e] at at4
    omega
  have hitHome := heavy (by omega)
  have gt := goal_full (show 0<n by omega)
  apply descending tail
  intro j
  by_cases same : j=i
  · subst j;omega
  have new : wt v j=wt u j := by rw [wt,wt,weight,weight,rest _ same]
  rw [new]
  by_cases home : (tiny n).1 j=(rowGoal n).1 j
  · rw [wt,weight,←home]
    exact (one_shift approach eq j).1
  have quiet : wt u j=wt (tiny n) j := by rw [wt,wt,weight,weight,still _ home]
  rw [quiet]
  exact Nat.le_of_not_lt fun high =>
    same (gt.1.unique _ _ (((profile j home).2.2 high).trans hitHome.symm))

theorem walk_one (ok : Solvable n x) (small : score n x≤3) (u : light x)
    (diff : x≠rowGoal n) : Exit.First n x 1 := by
  obtain ⟨y,e,better⟩ := lowering ok small u diff
  refine ⟨⟨y,.snoc .root e,by omega⟩,?_⟩
  intro z k less p
  have zero : k=0 := by omega
  subst k
  cases p
  exact Nat.le_refl _

theorem tail_cost {C : Breadth.Log n} {early : Bool}
    (ok : Solvable n x) (small : score n x≤3) (u : light x)
    (p : EHC.Phase early x y k C) : k=1 ∧ light y ∧ C.length≤16 := by
  have diff : x≠rowGoal n := by
    intro e
    have less := p.success.2.1
    rw [e,zero_score] at less
    omega
  have d := walk_one ok small u diff
  obtain ⟨w,eq,decrease⟩ := p.log.result d p.success
  have path := descent w (by omega)
  exact ⟨eq,descending path u,p.log.bound d⟩

#print axioms improvement
#print axioms tail_cost
end Geo.Basin.Tiny
