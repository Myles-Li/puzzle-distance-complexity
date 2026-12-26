-- SPDX-License-Identifier: MIT
-- 精确估价下，深度优先平局达到最少展开数，浅层优先平局达到最多展开数。
import TieWitness
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

variable [DecidableEq X]

theorem chronological (enum : Enumerates E next) (p : PrefixRun next h scale s t n st) :
    ∀ v∈st.queue, v.g≤n ∧ (v.g=n → Chain E s st.history v) := by
  induction p with
  | initRun =>
    intro v hv
    simp [init] at hv
    subst v
    exact ⟨Nat.le_refl _,fun _ => .root⟩
  | @step n st u _ least _ ih =>
    intro v hv
    rcases generated enum hv with old|⟨e,g⟩
    · have bound := (ih v old).1
      exact ⟨by omega,by intro; omega⟩
    obtain ⟨bound,chain⟩ := ih u least.1
    exact ⟨by omega,fun eq => .child (chain (by omega)) e g⟩

theorem exact_count (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale)
    (p : PrefixRun next (exactH E t scale) scale s t n st) :
    cardinal (st.history.map Node.x)=n := by
  rw [cardinal_distinct (past_no_repeat enum ret opt pos p),List.length_map]
  induction p with
  | initRun => rfl
  | step _ _ _ ih => exact congrArg Nat.succ ih

theorem arbitrary_limits (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale)
    (p : PrefixRun next (exactH E t scale) scale s t n st)
    (best : Minimum (exactH E t scale) scale st.queue u) (goal : u.x=t)
    (upper : List X) (cover : ∀ x, Between E s t D x → x≠t → x∈upper) :
    D≤n ∧ n≤cardinal upper ∧ (n=D ↔ Chain E s st.history u) := by
  have iv := run_inv enum p
  have val := pop_optimal iv (admissible_exact E t scale) pos best goal
  have depth := Nat.le_antisymm (val.2 _ opt.1) (opt.2 _ val.1)
  have price := chronological enum p u best.1
  refine ⟨by omega,?_,?_⟩
  · rw [←exact_count enum ret opt pos p]
    apply length_le (dedup_distinct _)
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ((mem_dedup _ _).mp hx)
    obtain ⟨a,d,b,e⟩ := past_interval enum ret opt pos p w hw
    exact (mem_dedup _ _).mpr (cover _ ⟨_,d,a,b,e⟩ (iv.noGoal _ hw))
  constructor
  · intro e; exact price.2 (by omega)
  intro direct
  have a := exact_count enum ret opt pos p
  rw [cardinal_distinct (past_no_repeat enum ret opt pos p),List.length_map,direct.length,depth] at a
  exact a.symm

theorem extrema (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale) :
    ∃ a first b last,
      trial next (exactH E t scale) scale D s t false=some (a,first) ∧
      trial next (exactH E t scale) scale D s t true=some (b,last) ∧
      cardinal (b.history.map Node.x)=D ∧
      (∀ x, x∈a.history.map Node.x ↔ Between E s t D x ∧ x≠t) ∧
      ∀ k st u, PrefixRun next (exactH E t scale) scale s t k st →
        Minimum (exactH E t scale) scale st.queue u → u.x=t →
        D≤k ∧ k≤cardinal (a.history.map Node.x) ∧ (k=D ↔ Chain E s st.history u) := by
  obtain ⟨a,u,n,b,v,p,q,_,_,_,_,_,_,size,closed⟩ := both_exact enum ret opt pos
  exact ⟨a,u,b,v,p,q,size,closed,
    fun _ _ _ tr least stop => arbitrary_limits enum ret opt pos tr least stop _
      (fun x m z => (closed x).mpr ⟨m,z⟩)⟩

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.extrema
