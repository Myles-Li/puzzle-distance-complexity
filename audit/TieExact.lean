-- SPDX-License-Identifier: MIT
-- 精确估价的最小键节点一定在最短路上。对不可达点距离的默认值不作可达性假设。
import TieShallow
import RelativeSearch
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

open Relative

-- 仅要求从起点可达的各状态均可去往目标。可逆图有解时自动满足。
def Returns (E : X → X → Prop) (s t : X) :=
  ∀ x k, Walk E s k x → ∃ d, Walk E x d t

theorem returns_of_reverse (rev : ∀ ⦃x y⦄, E x y → E y x)
    (solution : Walk E s D t) : Returns E s t := by
  intro x k path
  induction path with
  | root => exact ⟨_,solution⟩
  | snoc _ e ih =>
    obtain ⟨j,r⟩ := ih
    exact ⟨j+1,Walk.cons (rev e) r⟩

noncomputable def exactH (E : X → X → Prop) (t : X) (scale : Nat) (x : X) :=
  scale * distance E t x

theorem admissible_exact (E : X → X → Prop) (t : X) (scale : Nat) :
    Admissible E (exactH E t scale) scale t := by
  intro x k path
  exact Nat.mul_le_mul_left scale ((distance_exact path).2 _ path)

theorem key_exact (E : X → X → Prop) (t : X) (scale : Nat) (u : Node X) :
    score (exactH E t scale) scale u=scale*(u.g + distance E t u.x) :=
  (Nat.mul_add _ _ _).symm

def OptimalNode (E : X → X → Prop) (s t : X) (D : Nat) (u : Node X) :=
  Walk E s u.g u.x ∧ ∃ d, Walk E u.x d t ∧ u.g+d=D

theorem OptimalNode.low (a : OptimalNode E s t D u) (opt : Exact E s t D)
    (w : Walk E s k u.x) : u.g≤k := by
  obtain ⟨d,r,e⟩ := a.2
  have := opt.2 _ (w.join r)
  omega

theorem OptimalNode.key (a : OptimalNode E s t D u) (opt : Exact E s t D) (scale : Nat) :
    score (exactH E t scale) scale u=scale*D := by
  obtain ⟨d,r,e⟩ := a.2
  obtain ⟨p,lower⟩ := distance_exact r
  have := opt.2 _ (a.1.join p)
  have := lower _ r
  rw [key_exact,show u.g+distance E t u.x=D by omega]

theorem minimum_interval (iv : Inv E s t st) (ret : Returns E s t)
    (opt : Exact E s t D) (positive : 0<scale)
    (least : Minimum (exactH E t scale) scale st.queue u) :
    OptimalNode E s t D u := by
  have w := iv.queueOk.1 _ least.1
  obtain ⟨d,r⟩ := ret _ _ w
  have p := (distance_exact r).1
  have lower := opt.2 _ (w.join p)
  have key := score_bound iv (admissible_exact E t scale) opt.1 least
  rw [key_exact] at key
  exact ⟨w,_,p,Nat.le_antisymm (Nat.le_of_mul_le_mul_left key positive) lower⟩

variable [DecidableEq X]

theorem past_interval (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (positive : 0<scale)
    (trace : PrefixRun next (exactH E t scale) scale s t n st) :
    ∀ v∈st.history, OptimalNode E s t D v := by
  induction trace with
  | initRun => intro v hv; cases hv
  | step prior best _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact minimum_interval (run_inv enum prior) ret opt positive best
    exact ih _ h

theorem past_no_repeat (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (positive : 0<scale)
    (trace : PrefixRun next (exactH E t scale) scale s t n st) :
    Distinct (st.history.map Node.x) := by
  induction trace with
  | initRun => exact True.intro
  | @step _ st u prior least _ ih =>
    refine ⟨?_,ih⟩
    intro h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
    have w := (run_inv enum prior).queueOk.1 u least.1
    have cheap := (past_interval enum ret opt positive prior a ha).low opt (k:=u.g)
      (by rw [eq]; exact w)
    exact (run_inv enum prior).queueOk.2.1 u least.1 ⟨a,ha,eq,cheap⟩

theorem shallow_exact (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (positive : 0<scale)
    (done : Done next (exactH E t scale) scale s t false n st u) (x : X) :
    x∈st.history.map Node.x ↔ Between E s t D x ∧ x≠t := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨l,d,r,e⟩ := past_interval enum ret opt positive done.path.prefixRun v hv
    exact ⟨⟨v.g,d,l,r,e⟩,(done.path.inv enum).noGoal v hv⟩
  rintro ⟨w,ne⟩
  exact shallow_cover enum (admissible_exact E t scale) opt.2 done.path.prefixRun
    done.chosen done.goal w ne

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.past_no_repeat
#print axioms OptimalSearch.AStar.Tie.shallow_exact
