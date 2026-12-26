-- SPDX-License-Identifier: MIT
-- 同一实例与后继表上运行两条平局规则。按历史中的不同展开状态计数，取出终点不另计。
import TieDeep
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

variable [DecidableEq X]

theorem cardinal_distinct {xs : List X} (clean : Distinct xs) :
    cardinal xs=xs.length := by
  unfold cardinal
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [dedup,if_neg clean.1,List.length_cons,List.length_cons,ih clean.2]

theorem trace_count (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (positive : 0<scale)
    (tr : Trace next (exactH E t scale) scale s t deep n st) :
    cardinal (st.history.map Node.x)=n := by
  rw [cardinal_distinct (past_no_repeat enum ret opt positive tr.prefixRun),
    List.length_map,tr.length]

-- 在深度并列时，固定取队列中最先出现者，保证可执行。
def trial (next : X → List X) (h : X → Nat) (scale D : Nat)
    (s t : X) (deep : Bool) :=
  run next h scale t deep (allowance next s D) (init s)

theorem both_exact (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (positive : 0<scale) :
    ∃ shallow u n deep v,
      trial next (exactH E t scale) scale D s t false=some (shallow,u) ∧
      trial next (exactH E t scale) scale D s t true=some (deep,v) ∧
      Done next (exactH E t scale) scale s t false n shallow u ∧
      Done next (exactH E t scale) scale s t true D deep v ∧
      u.g=D ∧ v.g=D ∧ Chain E s deep.history v ∧
      cardinal (shallow.history.map Node.x)=n ∧
      cardinal (deep.history.map Node.x)=D ∧
      ∀ x, x∈shallow.history.map Node.x ↔ Between E s t D x ∧ x≠t := by
  have adm := admissible_exact E t scale
  obtain ⟨a,u,n,p,first,solved⟩ := solves enum adm positive opt.1 false
  obtain ⟨b,v,k,q,last,_⟩ := solves enum adm positive opt.1 true
  have value := Nat.le_antisymm (solved.2 _ opt.1) (opt.2 _ solved.1)
  obtain ⟨rfl,depth,path⟩ := deep_exact enum ret opt positive last
  exact ⟨a,u,n,b,v,p,q,first,last,value,depth,path,
    trace_count enum ret opt positive first.path,trace_count enum ret opt positive last.path,
    shallow_exact enum ret opt positive first⟩

theorem gap (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (positive : 0<scale)
    (out : I → X) (inj : ∀ i j, out i=out j → i=j)
    (many : ∀ i, Between E s t D (out i) ∧ out i≠t) :
    ∃ a u b v,
      trial next (exactH E t scale) scale D s t false=some (a,u) ∧
      trial next (exactH E t scale) scale D s t true=some (b,v) ∧
      u.x=t ∧ v.x=t ∧ u.g=D ∧ v.g=D ∧ Chain E s b.history v ∧
      cardinal (b.history.map Node.x)=D ∧
      ∀ codes : List I, Distinct codes → codes.length≤cardinal (a.history.map Node.x) := by
  obtain ⟨a,u,n,b,v,p,q,shallow,deep,f,g,path,_,c,_⟩ := both_exact enum ret opt positive
  exact ⟨a,u,b,v,p,q,shallow.goal,deep.goal,f,g,path,c,
    shallow_many enum (admissible_exact E t scale) opt.2 shallow out inj many⟩

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.both_exact
#print axioms OptimalSearch.AStar.Tie.gap
