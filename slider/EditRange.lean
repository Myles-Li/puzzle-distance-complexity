-- SPDX-License-Identifier: MIT
import EditCube

/-!
两类拼图都适用。距离至少三时，中间顶点全部可以选在中心码以外。
距离二且共同邻点均被删去时，使用第三位绕行。
-/
namespace Grid.Duo.Middle.Edition
open Physical PuzzleLogic SwitchCost
variable {B : Type} {q d k : Nat} {hd : 1≤d} {G : Graph B}
variable {A C D : B} {u v w : Code q d}
variable (T : Chart G q hd)

theorem direct (a : T.shows u A) (c : T.shows v C)
    (la : G.ok A) (lc : G.ok C) (long : 3≤distance u v) :
    Walk G A C (distance u v) := by
  generalize eq : distance u v=k at long ⊢
  induction k generalizing C v with
  | zero => omega
  | succ k ih =>
    by_cases three : k+1=3
    · rw [three]
      obtain ⟨x,y,e,g,h,first,second⟩ := bridge (reject q) hd (eq.trans three)
      obtain ⟨D,b,ld⟩ := spare_vertex T first
      obtain ⟨E,f,le⟩ := spare_vertex T second
      have p := next_on T (start_on T a la) a b e ld
      exact next_on T (next_on T p b f g le) f c h lc
    have vu := (Valley.commute v u).trans eq
    obtain ⟨i,diff,out⟩ := forward (reject q) hd (show 3≤distance v u by omega)
    obtain ⟨D,b,low⟩ := spare_vertex T out
    have first := closer i diff
    have recEq : distance u (flipBit i v)=k := by rw [Valley.commute]; omega
    exact next_on T (ih b low recEq (by omega)) b c
      ((Valley.commute _ _).trans (flip_cost i v)) lc

theorem around (a : T.shows u A) (c : T.shows v C)
    (la : G.ok A) (lc : G.ok C) (room : 3≤width q d)
    (dist : distance u v=2) (blocked : ¬Walk G A C 2) : Walk G A C 4 ∧ d=1 := by
  have obstacle (i) (diff : u i≠v i) : Failed (reject q) hd (flipBit i u) := by
    apply Classical.byContradiction
    intro out
    obtain ⟨_,e,ok⟩ := spare_vertex T out
    have near := closer i diff
    exact blocked (via T a c la lc (flip_cost i u) (by omega) e ok)
  obtain ⟨i,j,h,g,neq⟩ := two_edits (Nat.le_of_eq dist.symm)
  have ne : i≠j := fun e => neq (congrArg (fun z => flipBit z u) e)
  have hi := obstacle i h
  have hj := obstacle j g
  have once : d=1 := by
    have lo := apart hd hi.1 hj.1 neq
    have bound := adjacent_pair (flip_cost i u) (flip_cost j u)
    omega
  refine ⟨?_,once⟩
  obtain ⟨k,ki,kj⟩ := spare room i j
  have start := at_most_two (reject q) hd (flip_cost i u) (flip_cost j u) (flip_cost k u)
    neq (flip_apart (Ne.symm kj) _) (flip_apart ki _) hi hj
  have mid := independent (reject q) hd hi (flip_cost k _)
  have hi' : Failed (reject q) hd (flipBit j v) := by
    rw [←two_changes dist ne h g,flip_twice]
    exact hi
  have hj' : Failed (reject q) hd (flipBit i v) := by
    rw [←two_changes dist (Ne.symm ne) g h,flip_twice]
    exact hj
  have finish := at_most_two (reject q) hd (flip_cost i v) (flip_cost j v) (flip_cost k v)
    (flip_apart ne _) (flip_apart (Ne.symm kj) _) (flip_apart ki _) hj' hi'
  obtain ⟨_,s,ls⟩ := spare_vertex T start
  obtain ⟨_,m,lm⟩ := spare_vertex T mid
  obtain ⟨_,t,lt⟩ := spare_vertex T finish
  have near : distance (flipBit i u) v=1 := by have := closer i h; omega
  have p := next_on T (start_on T a la) a s (flip_cost k u) ls
  have p' := next_on T p s m ((flip_iso k u _).trans (flip_cost i u)) lm
  have p'' := next_on T p' m t ((flip_iso k _ _).trans near) lt
  exact next_on T p'' t c ((Valley.commute _ _).trans (flip_cost k v)) lc

#print axioms direct
#print axioms around

end Grid.Duo.Middle.Edition
