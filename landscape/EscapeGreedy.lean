/-
SPDX-License-Identifier: MIT
在同一首次降分停止规则下，与分层广度优先比较全前沿贪心。
直接沿用原有候选集合与最小曼哈顿和选取规则。最先触及低分盘以前必先展开完整严格阈值分量。
-/
import EscapeLength
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Improve
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

variable {C D E : List (Normal n)} {R h B : Nat}

def Done (s : Normal n) (C : List (Normal n)) :=
  ∃ x, Front.Pending s C x ∧ score n x<score n s

inductive Run (s : Normal n) (C : List (Normal n)) : List (Normal n) → Prop where
  | stay : Run s C C
  | push {D : List (Normal n)} {y : Normal n}
      (p : Run s C D) (more : ¬Done s D) (pick : Front.MinKey s D y) : Run s C (y::D)

theorem Run.join (p : Run s C D) (q : Run s D E) : Run s C E := by
  induction q with
  | stay => exact p
  | push _ m f ih => exact .push ih m f

theorem Run.usual (p : Run s C D) (pos : 0<score n s) : Front.Run s C D := by
  induction p with
  | stay => exact .stay
  | push _ m f ih =>
    exact .push ih (fun endp => m ⟨rowGoal n,endp,by rw [zero_score];exact pos⟩) f

theorem stop_early (p : Front.Run s C D) : Run s C D ∨ ∃ E, Run s C E ∧ Done s E := by
  induction p with
  | stay => exact .inl .stay
  | @push D _ _ _ pick ih =>
    rcases ih with pre|endp
    · by_cases stop : Done s D
      · exact .inr ⟨D,pre,stop⟩
      exact .inl (.push pre stop pick)
    exact .inr endp

theorem complete (ok : Solvable n s) (pos : 0<score n s) (p : Run s [] C) :
    ∃ D, Run s C D ∧ Done s D := by
  obtain ⟨D,q,done⟩ := Front.complete ok (p.usual pos)
  rcases stop_early q with run|early
  · exact ⟨D,run,_,done,by rw [zero_score];exact pos⟩
  exact early

theorem crossing (a : Trap n R h s x) (pos : 0<score n x) (p : Run x [] D) (done : Done x D) :
    Front.Crossed x x R R [] D := by
  have safe : Front.AllLow x x R R [] := by
    intro y pending low
    have same := pending.2.resolve_right (by simp)
    subst y
    exact ⟨0,.start low⟩
  rcases Front.either_side (.inl rfl) (Nat.le_refl _) safe (p.usual pos) with yes|⟨continuing,_⟩
  · exact yes
  obtain ⟨y,seen,lower⟩ := done
  obtain ⟨k,path⟩ := continuing y seen (by omega)
  have diff : y≠x := by intro eq;rw [eq] at lower;omega
  have bad := a.isolation _ _ path diff
  omega

def Cost (x : Normal n) (B : Nat) :=
  (∀ C, Run x [] C → ∃ D, Run x C D ∧ Done x D) ∧
  ∀ D, Run x [] D → Done x D → Distinct D ∧ B<D.length

theorem hard (a : Trap n R h s x) (pos : 0<score n x) (many : VolumeAtLeast n R B x) :
    Cost x B := by
  refine ⟨fun _ p => complete a.solvable pos p,?_⟩
  intro D p done
  obtain ⟨E,z,_,_,_,post,_,_,cover⟩ := crossing a pos p done
  have earlier := Front.many many cover
  have monotone {C D : List (Normal n)} (r : Front.Run x C D) : C.length≤D.length := by
    induction r with
    | stay => exact Nat.le_refl _
    | push _ _ _ ih => rw [List.length_cons]; omega
  have le := monotone post
  rw [List.length_cons] at le
  exact ⟨(p.usual pos).clean.1,by omega⟩

#print axioms crossing
#print axioms hard
end Geo.Basin.Improve
