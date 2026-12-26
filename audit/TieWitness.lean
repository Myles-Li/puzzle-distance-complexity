-- SPDX-License-Identifier: MIT
-- 任何实际弹出的最优终点都来自一条真实最短路，其所有前驱已在展开历史中。
import TieResults
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

variable {past : List (Node X)}

theorem Chain.prefix (p : Chain E s past u) (hv : v∈past) :
    Walk E s v.g v.x := by
  induction p with
  | root => cases hv
  | child prev _ _ ih =>
    rcases List.mem_cons.mp hv with rfl|old
    · exact prev.path
    exact ih old

theorem Chain.suffix (p : Chain E s past u) (hv : v∈past) :
    ∃ d, Walk E v.x d u.x ∧ v.g+d=u.g := by
  induction p with
  | root => cases hv
  | child _ e inc ih =>
    rcases List.mem_cons.mp hv with rfl|old
    · exact ⟨1,.snoc .root e,inc.symm⟩
    obtain ⟨d,w,g⟩ := ih old
    exact ⟨_,.snoc w e,by omega⟩

theorem Chain.unique (p : Chain E s past u)
    (low : ∀ k, Walk E s k u.x → u.g≤k) :
    Distinct (past.map Node.x) := by
  induction p with
  | root => exact True.intro
  | @child rest u v prior e inc ih =>
    have left : ∀ k, Walk E s k u.x → u.g≤k := by
      intro k w
      have := low _ (.snoc w e)
      omega
    refine ⟨?_,ih left⟩
    intro dup
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp dup
    have pre := prior.prefix hz
    rw [eq] at pre
    exact Nat.not_le_of_lt (prior.earlier _ hz) (left _ pre)

variable [DecidableEq X]

theorem generated_chain (enum : Enumerates E next) (run : PrefixRun next h scale s t n st) :
    ∀ v∈st.queue, ∃ past, Chain E s past v ∧ ∀ z∈past, z∈st.history := by
  induction run with
  | initRun =>
    intro v hv
    simp [init] at hv
    subst v
    exact ⟨[],.root,by simp⟩
  | @step _ st u _ least _ ih =>
    intro v hv
    rcases generated enum hv with old|⟨e,g⟩
    · obtain ⟨past,p,sub⟩ := ih v old
      exact ⟨past,p,fun z m => List.mem_cons_of_mem _ (sub _ m)⟩
    obtain ⟨past,p,sub⟩ := ih u least.1
    refine ⟨u::past,.child p e g,?_⟩
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact List.mem_cons_self _ _
    exact List.mem_cons_of_mem _ (sub _ m)

theorem cost_minimum (enum : Enumerates E next) (trace : PrefixRun next h scale s t n st)
    (hit : u∈st.queue) (goal : u.x=t) (low : ∀ k, Walk E s k t → u.g≤k) :
    u.g≤cardinal (st.history.map Node.x) := by
  obtain ⟨past,p,sub⟩ := generated_chain enum trace u hit
  have c := p.unique (by rw [goal]; exact low)
  have m : ∀ x∈past.map Node.x, x∈dedup (st.history.map Node.x) := by
    intro x hx
    obtain ⟨v,hv,e⟩ := List.mem_map.mp hx
    exact (mem_dedup _ _).mpr (List.mem_map.mpr ⟨v,sub _ hv,e⟩)
  have := length_le c m
  rw [List.length_map,p.length] at this
  exact this

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.cost_minimum
