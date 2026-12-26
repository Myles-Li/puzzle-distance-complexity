/-
SPDX-License-Identifier: MIT
生成目标立即停。返回值是生成目标前的队态及正在展开的父节点。
此前已完全展开的结点都在 history 内，当轮父节点另记。初盘已解时直接返回零。
-/
import TieResults
import GeoResult
set_option maxHeartbeats 1000000
namespace OptimalSearch.AStar.Early
open Tie
variable {X : Type} {E : X → X → Prop} {next : X → List X}
  {H G : X → Nat} {s t : X} {u : Node X} {st : State X}
  {L n D : Nat} {mode : Option Bool} {deep : Bool}

-- none 允许任意平局。some true 和 some false 分别按深度降序和升序。
def Picked (mode : Option Bool) (H : X → Nat) (L : Nat)
    (q : List (Node X)) (u : Node X) :=
  match mode with
  | none => Minimum H L q u
  | some b => Best H L b q u

theorem Picked.minimal (a : Picked mode H L st.queue u) : Minimum H L st.queue u := by
  cases mode with
  | none => exact a
  | some b => exact Best.least a

variable [DecidableEq X]

inductive BeforeHit (next : X → List X) (H : X → Nat) (L : Nat)
    (s t : X) (mode : Option Bool) : Nat → State X → Prop where
  | start (apart : s≠t) : BeforeHit next H L s t mode 0 (init s)
  | step {n : Nat} {st : State X} {u : Node X}
      (path : BeforeHit next H L s t mode n st)
      (chosen : Picked mode H L st.queue u)
      (clear : t∉next u.x) :
      BeforeHit next H L s t mode (n+1) (expand next st u)

theorem BeforeHit.absent (p : BeforeHit next H L s t mode n st) :
    ∀ v∈st.queue, v.x≠t := by
  induction p with
  | start ne =>
    intro v hv
    simp [init] at hv
    subst v
    exact ne
  | step _ _ clear ih =>
    intro v hv
    rcases visit_source hv with old|⟨hit,_⟩
    · exact ih v ((mem_retain _ _ _).mp old).1
    intro e
    rw [e] at hit
    exact clear hit

theorem BeforeHit.prefix (p : BeforeHit next H L s t mode n st) :
    PrefixRun next H L s t n st := by
  induction p with
  | start => exact .initRun
  | step p b _ ih => exact .step ih b.minimal (p.absent _ b.minimal.1)

theorem BeforeHit.trace (p : BeforeHit next H L s t (some deep) n st) :
    Tie.Trace next H L s t deep n st := by
  induction p with
  | start => exact .start
  | step p b _ ih => exact .step ih b (p.absent _ b.minimal.1)

structure Found (next : X → List X) (H : X → Nat) (L : Nat) (s t : X) (mode : Option Bool)
    (n : Nat) (st : State X) (u : Node X) : Prop where
  path : BeforeHit next H L s t mode n st
  chosen : Picked mode H L st.queue u
  hit : t∈next u.x

theorem Found.inv (a : Found next H L s t mode n st u) (enum : Enumerates E next) :
    Inv E s t st := run_inv enum a.path.prefix

theorem Found.not_goal (a : Found next H L s t mode n st u) :
    u.x≠t := a.path.absent _ a.chosen.minimal.1

theorem Found.edge (a : Found next H L s t mode n st u) (enum : Enumerates E next) :
    E u.x t := (enum _ _).mp a.hit

theorem Found.walk (a : Found next H L s t mode n st u) (enum : Enumerates E next) :
    Walk E s (u.g+1) t :=
  .snoc ((a.inv enum).queueOk.1 _ a.chosen.minimal.1) (a.edge enum)


def run (next : X → List X) (H : X → Nat) (L : Nat) (t : X) (deep : Bool) :
    Nat → State X → Option (State X × Node X)
  | 0, _ => none
  | fuel+1, a =>
    match Tie.pick H L deep a.queue with
    | none => none
    | some v => if t∈next v.x then some (a,v)
      else run next H L t deep fuel (expand next a v)

def trial (next : X → List X) (H : X → Nat) (L D : Nat) (s t : X) (deep : Bool) :=
  if s=t then some (init s,⟨s,0⟩) else
    run next H L t deep (allowance next s D) (init s)

theorem finishes (enum : Enumerates E next) (adm : Admissible E H L t)
    (positive : 0<L) (solution : Walk E s D t)
    {fuel : Nat} (path : BeforeHit next H L s t (some deep) n st)
    (enough : remaining next s D st < fuel) :
    ∃ a v k, run next H L t deep fuel st=some (a,v) ∧
      Found next H L s t (some deep) k a v := by
  induction fuel generalizing n st with
  | zero => omega
  | succ fuel ih =>
    have iv := run_inv enum path.prefix
    rcases Tie.choice H L deep st.queue with empty|⟨v,hv,best⟩
    · obtain ⟨z,hz,_⟩ := nonempty iv adm solution
      rw [empty] at hz
      contradiction
    by_cases hit : t∈next v.x
    · exact ⟨st,v,n,by simp [run,hv,hit],path,best,hit⟩
    have := consumes enum iv adm positive solution best.least
    obtain ⟨a,w,k,r,z⟩ := ih (.step path best hit) (by omega)
    exact ⟨a,w,k,by simp [run,hv,hit,r],z⟩

theorem stops (enum : Enumerates E next) (adm : Admissible E H L t)
    (positive : 0<L) (solution : Walk E s D t) (apart : s≠t) (deep : Bool) :
    ∃ a v k, trial next H L D s t deep=some (a,v) ∧
      Found next H L s t (some deep) k a v := by
  obtain ⟨a,v,k,r,z⟩ := finishes (deep:=deep) enum adm positive solution
    (.start apart) (Nat.lt_succ_self _)
  exact ⟨a,v,k,by simp only [trial,if_neg apart,allowance,r],z⟩

#print axioms stops
end OptimalSearch.AStar.Early
