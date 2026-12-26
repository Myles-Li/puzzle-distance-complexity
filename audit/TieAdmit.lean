-- SPDX-License-Identifier: MIT
-- 根估价恰好且一致时，所有可达队列项键值不低于最优值。每条最短路可以通过平局选择实现。
import TieDeep
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

def Monotone (E : X → X → Prop) (h : X → Nat) (scale : Nat) :=
  ∀ ⦃x y⦄, E x y → h x≤h y+scale

theorem Monotone.path (m : Monotone E h scale) (w : Walk E s k x) :
    h s≤scale*k+h x := by
  induction w with
  | root => simp
  | snoc _ e ih =>
    have := m e
    rw [Nat.mul_succ]
    omega

theorem best_deep (iv : Inv E s t st) (adm : Admissible E h scale t)
    (m : Monotone E h scale) (sat : h s=scale*D)
    (hit : u∈st.queue) (high : ∀ v∈st.queue, v.g≤u.g)
    (r : Walk E u.x d t) (eq : u.g+d=D) : Best h scale true st.queue u := by
  refine ⟨hit,?_⟩
  intro v hv
  have lo := m.path (iv.queueOk.1 _ hv)
  have aux := adm _ _ r
  have bound : scale*u.g + h u.x≤h s := by
    rw [sat,←eq,Nat.mul_add]
    omega
  have cmp := high v hv
  simp only [Before,score,if_true]
  omega

variable [DecidableEq X]

theorem cap_trace (enum : Enumerates E next) (prior : Trace next h scale s t deep n st) :
    ∀ v∈st.queue, v.g≤n := by
  induction prior with
  | start =>
    intro v hv
    simp [init] at hv
    subst v
    exact Nat.le_refl _
  | step _ b _ ih =>
    intro v hv
    rcases generated enum hv with old|⟨_,e⟩
    · exact Nat.le.step (ih v old)
    rw [e]
    exact Nat.succ_le_succ (ih _ b.1)

theorem child_present (enum : Enumerates E next) (iv : Inv E s t st)
    (opt : Exact E s t D) (path : Chain E s st.history u)
    (hit : u∈st.queue) (more : u.x≠t)
    (e : E u.x v.x) (inc : v.g=u.g+1)
    (r : Walk E v.x d t) (eq : v.g+d=D) :
    v∈(expand next st u).queue := by
  have after := after_expand enum iv hit more
  have kn := after.children u (List.mem_cons_self _ _) v.x e
  have low : ∀ w : Node X, Walk E s w.g w.x → w.x=v.x → v.g≤w.g := by
    intro w pre x
    rw [x] at pre
    have := opt.2 _ (pre.join r)
    omega
  rcases kn with ⟨w,hw,x,_⟩|⟨w,hw,x,g⟩
  · have min := low w (after.pastOk w hw) x
    rcases List.mem_cons.mp hw with rfl|old
    · omega
    have := path.earlier _ old
    omega
  have min := low w (after.queueOk.1 w hw) x
  have same : w=v := by
    cases w; cases v
    simp only [Node.mk.injEq] at *
    exact ⟨x,by omega⟩
  exact same ▸ hw

theorem realize (enum : Enumerates E next) (adm : Admissible E h scale t)
    (m : Monotone E h scale) (sat : h s=scale*D) (opt : Exact E s t D)
    {past : List (Node X)} (p : Chain E s past u)
    (r : Walk E u.x d t) (eq : u.g+d=D) :
    ∃ st, Trace next h scale s t true u.g st ∧
      st.history=past ∧ Best h scale true st.queue u := by
  induction p generalizing d with
  | root =>
    refine ⟨init s,.start,rfl,?_⟩
    exact ⟨by simp [init],fun v hv => by
      simp [init] at hv
      subst v; exact Before.refl _ _ _ _⟩
  | @child past u v p e inc ih =>
    obtain ⟨st,tr,hist,best⟩ := ih (Walk.cons e r) (by omega)
    have more : u.x≠t := by
      intro goal
      have a := p.path
      rw [goal] at a
      have := opt.2 _ a
      omega
    have atU : Chain E s st.history u := hist.symm ▸ p
    have member := child_present enum (tr.inv enum) opt atU best.1 more e inc r eq
    have a : Trace next h scale s t true v.g (expand next st u) := by
      rw [inc]
      exact .step tr best more
    exact ⟨_,a,congrArg (List.cons u) hist,
      best_deep (a.inv enum) adm m sat member (cap_trace enum a) r eq⟩

theorem chain_of_walk (p : Walk E s k x) :
    ∃ past, Chain E s past ⟨x,k⟩ := by
  induction p with
  | root => exact ⟨[],.root⟩
  | snoc _ e ih =>
    obtain ⟨past,path⟩ := ih
    exact ⟨_,.child path e rfl⟩

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.realize
