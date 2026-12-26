/-
SPDX-License-Identifier: MIT
每次 IDA* 失败后返回的有限新阈值，来自某个实际生成的搜索帧。
这让我们可以排除最优解之前不可能出现的中间阈值。
-/
import TraceComplete
open OptimalSearch OptimalSearch.AStar.Tie
namespace Geo.Near
set_option maxHeartbeats 1250000
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {H : X → Nat} {D L a b k r : Nat}
open OptimalSearch.IDAStar
variable {prune : Bool} {u v : Frame X} {log : List (Frame X)} {T j : Nat}

def Carries (P : Nat → Prop) : Result X → Prop
  | .failed (some k) _ => P k
  | _ => True

theorem carries_merge {P : Nat → Prop} {a : Option Nat} {l} {res : Result X}
    (left : Carries P (.failed a l)) (right : Carries P res) : Carries P (merge a l res) := by
  cases res with
  | solved u r => trivial
  | failed b r =>
    cases a with
    | none => cases b <;> exact right
    | some p =>
      cases b with
      | none => exact left
      | some q =>
        change P (min p q)
        by_cases h : p≤q
        · rw [Nat.min_eq_left h]
          exact left
        rw [Nat.min_eq_right (by omega)]
        exact right

theorem carries_forest {P : Nat → Prop} {f : Frame X → Result X}
    {xs : List (Frame X)} (each : ∀ u∈xs, Carries P (f u)) :
    Carries P (forest f xs) := by
  induction xs with
  | nil => trivial
  | cons u xs ih =>
    have a := each u (by simp)
    have b := ih (fun v m => each _ (List.mem_cons_of_mem _ m))
    rw [forest]
    cases e : f u with
    | solved _ _ => trivial
    | failed _ _ =>
      rw [e] at a
      exact carries_merge a b

def Generated (E : X → X → Prop) (s : X) (H : X → Nat) (L j : Nat) :=
  ∃ v, Linked E s v ∧ key H L v=j

variable [DecidableEq X]

theorem carries_visit (enum : Enumerates E next) (p : Linked E s u)
    (H : X → Nat) (L T : Nat) (t : X) (prune : Bool) (fuel : Nat) :
    Carries (Generated E s H L) (visit next H L T t prune fuel u) := by
  induction fuel generalizing u with
  | zero => exact ⟨u,p,rfl⟩
  | succ fuel ih =>
    rw [visit]
    split
    · exact ⟨u,p,rfl⟩
    split
    · trivial
    have ok : Carries (Generated E s H L)
        (forest (visit next H L T t prune fuel) (sons next prune u)) := by
      apply carries_forest
      intro v hv
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp hv
      exact ih (.step p ((enum _ y).mp (List.mem_filter.mp m).1))
    cases e : forest (visit next H L T t prune fuel) (sons next prune u) with
    | solved _ _ => trivial
    | failed b l =>
      rw [e] at ok
      cases b <;> exact ok

theorem returned (enum : Enumerates E next)
    (bad : IDAStar.trial next H L s t prune T=.failed (some j) log) :
    Generated E s H L j := by
  have ok : Carries (Generated E s H L) (IDAStar.trial next H L s t prune T) :=
    carries_visit enum .start H L T t prune _
  rw [bad] at ok
  exact ok

#print axioms returned
end Geo.Near

