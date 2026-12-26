-- SPDX-License-Identifier: MIT
-- 可执行的平局规则和可达终点的完整运行。沿用 AStar 实际入队、重开和去重操作。
import TiePick
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

variable [DecidableEq X]

inductive Trace (next : X → List X) (h : X → Nat) (scale : Nat)
    (s t : X) (deep : Bool) : Nat → State X → Prop where
  | start : Trace next h scale s t deep 0 (init s)
  | step {n : Nat} {st : State X} {u : Node X}
      (prior : Trace next h scale s t deep n st)
      (best : Best h scale deep st.queue u) (more : u.x≠t) :
      Trace next h scale s t deep (n+1) (expand next st u)

theorem Trace.prefixRun (a : Trace next h scale s t deep n st) :
    PrefixRun next h scale s t n st := by
  induction a with
  | start => exact .initRun
  | step _ b ne ih => exact .step ih b.least ne

theorem Trace.inv (a : Trace next h scale s t deep n st) (enum : Enumerates E next) :
    Inv E s t st := run_inv enum a.prefixRun

theorem Trace.length (a : Trace next h scale s t deep n st) :
    st.history.length=n := by
  induction a with
  | start => rfl
  | step _ _ _ ih => exact congrArg Nat.succ ih

def run (next : X → List X) (h : X → Nat) (scale : Nat) (t : X) (deep : Bool) :
    Nat → State X → Option (State X × Node X)
  | 0, _ => none
  | fuel+1, a =>
    match pick h scale deep a.queue with
    | none => none
    | some u => if u.x=t then some (a,u)
      else run next h scale t deep fuel (expand next a u)

structure Done (next : X → List X) (h : X → Nat) (scale : Nat) (s t : X) (deep : Bool)
    (n : Nat) (st : State X) (u : Node X) : Prop where
  path : Trace next h scale s t deep n st
  chosen : Best h scale deep st.queue u
  goal : u.x=t

theorem Done.optimal (done : Done next h scale s t deep n st u) (enum : Enumerates E next)
    (adm : Admissible E h scale t) (positive : 0<scale) :
    Exact E s t u.g :=
  pop_optimal (done.path.inv enum) adm positive done.chosen.least done.goal

theorem reaches (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (sol : Walk E s D t)
    {fuel : Nat} (prior : Trace next h scale s t deep n st)
    (enough : remaining next s D st < fuel) :
    ∃ final u k, run next h scale t deep fuel st=some (final,u) ∧
      Done next h scale s t deep k final u := by
  induction fuel generalizing st n with
  | zero => omega
  | succ fuel ih =>
    have inv := prior.inv enum
    rcases choice h scale deep st.queue with empty|⟨u,picked,best⟩
    · obtain ⟨v,hv,_⟩ := nonempty inv adm sol
      rw [empty] at hv
      contradiction
    by_cases goal : u.x=t
    · exact ⟨st,u,n,by simp [run,picked,goal],prior,best,goal⟩
    have w := consumes enum inv adm positive sol best.least
    obtain ⟨final,v,k,out,done⟩ := ih (.step prior best goal) (by omega)
    exact ⟨final,v,k,by simp [run,picked,goal,out],done⟩

def allowance (next : X → List X) (s : X) (D : Nat) := remaining next s D (init s)+1

theorem solves (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (sol : Walk E s D t) (deep : Bool) :
    ∃ st u n, run next h scale t deep (allowance next s D) (init s)=some (st,u) ∧
      Done next h scale s t deep n st u ∧ Exact E s t u.g := by
  obtain ⟨st,u,n,r,p⟩ := reaches (deep:=deep) enum adm positive sol .start (Nat.lt_succ_self _)
  exact ⟨st,u,n,r,p,p.optimal enum adm positive⟩

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.solves
