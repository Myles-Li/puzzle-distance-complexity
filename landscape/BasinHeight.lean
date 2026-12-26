/-
SPDX-License-Identifier: MIT
对任意高度预算，若每个可解非目标盘能以这个额外高度走到更低分盘，
则每个可解盘都能在同一额外高度内求解。此时不额外限制路径长度。
-/
import BasinSearch
open Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 900000

def ReachBound (n B : Nat) :=
  ∀ x, Solvable n x → ∃ k, Under n (score n x+B+1) x k (rowGoal n)

theorem coincident {n B : Nat} : EscapeBound n B ↔ ReachBound n B := by
  constructor
  · intro esc x ok
    generalize price : score n x=t
    induction t using Nat.strongInductionOn generalizing x with
    | ind t ih =>
      by_cases same : x=rowGoal n
      · subst x
        exact ⟨0,.start (by omega)⟩
      obtain ⟨y,k,lower,path⟩ := esc x ok same
      obtain ⟨full,m,sol⟩ := ok
      have ry : Solvable n y :=
        ⟨walk_full full path.path,_,(reverse_path path.path).join sol⟩
      obtain ⟨l,q⟩ := ih (score n y) (by omega) y ry rfl
      exact ⟨k+l,(path.weaken (by omega)).join (q.weaken (by omega))⟩
  intro all x ok diff
  obtain ⟨k,p⟩ := all x ok
  have ne : score n x≠0 := by
    intro eq
    apply diff
    have full : Filled n (rowGoal n) := by
      have pos := ok.1.1.blank
      unfold ClearRows.InBoard at pos
      exact goal_full (by omega)
    exact zero_move full ok.1.1 eq
  exact ⟨_,_,by rw [zero_score]; omega,p⟩

#print axioms coincident
end Geo.Basin
