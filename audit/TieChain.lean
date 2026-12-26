-- SPDX-License-Identifier: MIT
-- 每次扩展后，队中每一项要么来自旧队列，要么恰为本次扩展所生成的子项。
import TieRun
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

inductive Chain (E : X → X → Prop) (s : X) :
    List (Node X) → Node X → Prop where
  | root : Chain E s [] ⟨s,0⟩
  | child {past : List (Node X)} {u v : Node X} (a : Chain E s past u)
      (e : E u.x v.x) (inc : v.g=u.g+1) : Chain E s (u::past) v

theorem Chain.length {past : List (Node X)} (a : Chain E s past u) :
    past.length=u.g := by
  induction a with
  | root => rfl
  | child _ _ inc ih => rw [List.length_cons,ih,inc]

theorem Chain.earlier {past : List (Node X)} (a : Chain E s past u) :
    ∀ v∈past, v.g<u.g := by
  induction a with
  | root => intro v hv; cases hv
  | child _ _ inc ih =>
    intro v hv
    rw [inc]
    rcases List.mem_cons.mp hv with rfl|m
    · exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (ih _ m)

theorem Chain.path {past : List (Node X)} (a : Chain E s past u) :
    Walk E s u.g u.x := by
  induction a with
  | root => exact .root
  | child _ e inc ih => rw [inc]; exact .snoc ih e

theorem split_first (p : Walk E x d t) (positive : 0<d) :
    ∃ y k, E x y ∧ Walk E y k t ∧ d=k+1 := by
  induction p with
  | root => omega
  | @snoc k y t p e ih =>
    cases k with
    | zero =>
      cases p
      exact ⟨_,0,e,.root,rfl⟩
    | succ k =>
      obtain ⟨z,j,step,rest,len⟩ := ih (by omega)
      exact ⟨z,j+1,step,.snoc rest e,by omega⟩

variable [DecidableEq X] {past : List (Node X)}

theorem relax_source (m : v∈relax past q u) : v∈q ∨ v=u := by
  unfold relax at m
  split at m
  · exact .inl m
  rcases List.mem_cons.mp m with e|h
  · exact .inr e
  exact .inl ((mem_retain _ _ _).mp h).1

theorem visit_source {xs : List X} (m : v∈visitAll past k q xs) :
    v∈q ∨ v.x∈xs ∧ v.g=k := by
  induction xs generalizing q with
  | nil => exact .inl m
  | cons x xs ih =>
    rcases ih m with h|⟨hx,g⟩
    · rcases relax_source h with old|rfl
      · exact .inl old
      exact .inr ⟨by simp,rfl⟩
    exact .inr ⟨List.mem_cons_of_mem _ hx,g⟩

theorem generated (enum : Enumerates E next) (member : v∈(expand next st u).queue) :
    v∈st.queue ∨ E u.x v.x ∧ v.g=u.g+1 := by
  rcases visit_source member with old|⟨m,g⟩
  · exact .inl ((mem_retain _ _ _).mp old).1
  exact .inr ⟨(enum _ _).mp m,g⟩

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.generated
#print axioms OptimalSearch.AStar.Tie.Chain.path
