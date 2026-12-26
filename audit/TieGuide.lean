-- SPDX-License-Identifier: MIT
-- 同分同深时可以传入建议次序。每一步重验优先级，不合条件时回退到原有可执行平局选择。
import TieAdmit
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

variable [DecidableEq X]

def accepted (h : X → Nat) (scale : Nat) (deep : Bool)
    (q : List (Node X)) (u : Node X) : Bool :=
  decide (u∈q) && q.all (fun v => decide (Before h scale deep u v))

theorem accepted_iff : accepted h scale deep q u=true ↔ Best h scale deep q u := by
  simp [accepted,Best,List.all_eq_true]

def suggest (h : X → Nat) (scale : Nat) (deep : Bool)
    (q : List (Node X)) (guide : List (Node X)) : Option (Node X) :=
  match guide with
  | [] => pick h scale deep q
  | u::_ => if accepted h scale deep q u then some u else pick h scale deep q

theorem suggested (h : X → Nat) (scale : Nat) (deep : Bool)
    (q guide : List (Node X)) :
    q=[] ∨ ∃ u, suggest h scale deep q guide=some u ∧ Best h scale deep q u := by
  cases guide with
  | nil => exact choice h scale deep q
  | cons u l =>
    unfold suggest
    simp only
    split
    · next e => exact .inr ⟨u,rfl,accepted_iff.mp e⟩
    exact choice h scale deep q

def guided (next : X → List X) (h : X → Nat) (scale : Nat) (t : X) (deep : Bool) :
    Nat → List (Node X) → State X → Option (State X × Node X)
  | 0, _, _ => none
  | fuel+1, guide, a =>
    match suggest h scale deep a.queue guide with
    | none => none
    | some u => if u.x=t then some (a,u)
      else guided next h scale t deep fuel (guide.drop 1) (expand next a u)

theorem replay (tr : Trace next h scale s t deep n st) (fuel : Nat) (rest : List (Node X)) :
    guided next h scale t deep (n+fuel) (st.history.reverse++rest) (init s) =
      guided next h scale t deep fuel rest st := by
  induction tr generalizing fuel rest with
  | start => simp [init]
  | @step n st u _ best more ih =>
    change guided next h scale t deep (n+1+fuel) ((u::st.history).reverse++rest) (init s) = _
    rw [show n+1+fuel=n+(fuel+1) by omega,List.reverse_cons,List.append_assoc]
    change guided next h scale t deep (n+(fuel+1)) (st.history.reverse++u::rest) (init s) = _
    rw [ih]
    simp [guided,suggest,accepted_iff.mpr best,more]

theorem full_replay (done : Done next h scale s t deep n st u) (fuel : Nat) :
    guided next h scale t deep (n+(fuel+1)) (st.history.reverse++[u]) (init s)=some (st,u) := by
  rw [replay done.path]
  simp [guided,suggest,accepted_iff.mpr done.chosen,done.goal]

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.full_replay
