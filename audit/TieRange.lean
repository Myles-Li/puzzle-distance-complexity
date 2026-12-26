-- SPDX-License-Identifier: MIT
-- 浅优先切换到深优先恰能实现从最短路长度到全部非终点最短路区间大小之间的每个整数。
import TieComplete
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

variable [DecidableEq X]

theorem prefix_range (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale)
    (e : Early next (exactH E t scale) scale s t n st) :
    ∃ r, Level E s t D r st ∧
      ∀ k, D≤k → k+r≤n+D → Counts next (exactH E t scale) scale s t D k := by
  induction e with
  | start =>
    refine ⟨0,level_start opt,?_⟩
    intro k lo hi
    exact count_at enum ret opt pos .start (level_start opt) (by omega)
  | @step n st u prior picked best more ih =>
    obtain ⟨r,level,old⟩ := ih
    have iv := prior.trace.inv enum
    have middle := minimum_interval iv ret opt pos best.least
    obtain ⟨j,up,_,_,new⟩ := level.advance iv enum opt best.1 middle more
    refine ⟨j,new,?_⟩
    intro k lo hi
    by_cases prev : k+r≤n+D
    · exact old k lo prev
    exact count_at enum ret opt pos (.step prior picked best more) new (by omega)

def IntervalList (E : X → X → Prop) (s t : X) (D : Nat) (xs : List X) :=
  Distinct xs ∧ ∀ x, x∈xs ↔ Between E s t D x ∧ x≠t

theorem range (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale) :
    ∃ xs, IntervalList E s t D xs ∧
      ∀ k, Counts next (exactH E t scale) scale s t D k ↔ D≤k ∧ k≤xs.length := by
  have adm := admissible_exact E t scale
  obtain ⟨n,st,u,p,best,goal⟩ := early_end enum adm pos opt.1 .start (Nat.lt_succ_self _)
  have done : Done next (exactH E t scale) scale s t false n st u := ⟨p.trace,best,goal⟩
  have cover := shallow_exact enum ret opt pos done
  have clean := past_no_repeat enum ret opt pos p.trace.prefixRun
  refine ⟨st.history.map Node.x,⟨clean,cover⟩,?_⟩
  intro k
  constructor
  · rintro ⟨early,f,v,_,out,sz⟩
    obtain ⟨m,tr,least,root⟩ := switched_sound enum adm opt.1 .initRun out
    have bounds := arbitrary_limits enum ret opt pos tr least root (st.history.map Node.x)
      (fun x a b => (cover x).mpr ⟨a,b⟩)
    rw [exact_count enum ret opt pos tr] at sz
    rw [cardinal_distinct clean] at bounds
    exact sz ▸ And.intro bounds.1 bounds.2.1
  rintro ⟨lo,hi⟩
  obtain ⟨r,level,fill⟩ := prefix_range enum ret opt pos p
  rw [List.length_map,p.trace.length] at hi
  have upper := level.le
  exact fill k lo (by omega)

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.range
