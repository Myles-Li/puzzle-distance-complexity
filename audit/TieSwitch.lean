-- SPDX-License-Identifier: MIT
-- 前若干步固定取小 g，之后固定取大 g。同深同键时按原队列次序。
import TieLevel
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

variable [DecidableEq X]

def switched (next : X → List X) (h : X → Nat) (scale : Nat) (t : X) :
    Nat → Nat → State X → Option (State X × Node X)
  | 0, _, _ => none
  | fuel+1, early, a =>
    match pick h scale (early==0) a.queue with
    | none => none
    | some u => if u.x=t then some (a,u)
      else switched next h scale t fuel (early-1) (expand next a u)

inductive Early (next : X → List X) (h : X → Nat) (scale : Nat)
    (s t : X) : Nat → State X → Prop where
  | start : Early next h scale s t 0 (init s)
  | step {n : Nat} {st : State X} {u : Node X}
      (prior : Early next h scale s t n st)
      (picked : pick h scale false st.queue=some u)
      (best : Best h scale false st.queue u) (more : u.x≠t) :
      Early next h scale s t (n+1) (expand next st u)

theorem Early.trace (e : Early next h scale s t n st) :
    Trace next h scale s t false n st := by
  induction e with
  | start => exact .start
  | step _ _ best ne ih => exact .step ih best ne

theorem Early.replay (e : Early next h scale s t n st) (fuel left : Nat) :
    switched next h scale t (n+fuel) (n+left) (init s) =
      switched next h scale t fuel left st := by
  induction e generalizing fuel left with
  | start => simp [init]
  | @step n st u _ picked _ more ih =>
    rw [show n+1+fuel=n+(fuel+1) by omega,show n+1+left=n+(left+1) by omega,ih]
    simp [switched,picked,more]

theorem early_end (enum : Enumerates E next) (adm : Admissible E h scale t)
    (pos : 0<scale) (sol : Walk E s D t) {fuel : Nat}
    (e : Early next h scale s t n st) (room : remaining next s D st < fuel) :
    ∃ m f v, Early next h scale s t m f ∧ Best h scale false f.queue v ∧ v.x=t := by
  induction fuel generalizing n st with
  | zero => omega
  | succ fuel ih =>
    have iv := e.trace.inv enum
    rcases choice h scale false st.queue with empty|⟨u,picked,best⟩
    · obtain ⟨v,hv,_⟩ := nonempty iv adm sol
      rw [empty] at hv
      contradiction
    by_cases goal : u.x=t
    · exact ⟨n,st,u,e,best,goal⟩
    have w := consumes enum iv adm pos sol best.least
    exact ih (.step e picked best goal) (by omega)

theorem switched_sound (enum : Enumerates E next) (adm : Admissible E h scale t)
    (sol : Walk E s D t) {fuel early : Nat}
    {final : State X} {v : Node X}
    (p : PrefixRun next h scale s t n st)
    (result : switched next h scale t fuel early st=some (final,v)) :
    ∃ k, PrefixRun next h scale s t k final ∧ Minimum h scale final.queue v ∧ v.x=t := by
  induction fuel generalizing n st early with
  | zero => contradiction
  | succ fuel ih =>
    have iv := run_inv enum p
    rcases choice h scale (early==0) st.queue with empty|⟨u,picked,best⟩
    · obtain ⟨v,hv,_⟩ := nonempty iv adm sol
      rw [empty] at hv
      contradiction
    rw [switched,picked] at result
    by_cases goal : u.x=t
    · simp [goal] at result
      obtain ⟨rfl,rfl⟩ := result
      exact ⟨_,p,best.least,goal⟩
    simp only [if_neg goal] at result
    exact ih (.step p best.least goal) result

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.switched_sound
#print axioms OptimalSearch.AStar.Tie.Early.replay
