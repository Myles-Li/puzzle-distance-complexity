-- SPDX-License-Identifier: MIT
-- 精确估价偏好更深节点时，所有合法平局运行均沿单条最短路，不会切换支路。
import TieExact
import TieChain
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

structure Ready (E : X → X → Prop) (s t : X) (D n : Nat) (st : State X) : Prop where
  cap : ∀ v∈st.queue, v.g≤n
  direct : ∀ v∈st.queue, v.g=n → Chain E s st.history v
  openPath : ∃ v∈st.queue, v.g=n ∧ OptimalNode E s t D v

theorem ready_start (opt : Exact E s t D) : Ready E s t D 0 (init s) := by
  refine ⟨?_,?_,⟨s,0⟩,by simp [init],rfl,.root,D,opt.1,Nat.zero_add _⟩
  · intro v hv; simp [init] at hv; subst v; exact Nat.le_refl _
  intro v hv _
  simp [init] at hv
  subst v
  exact .root

theorem Ready.selected (a : Ready E s t D n st) (iv : Inv E s t st)
    (ret : Returns E s t) (opt : Exact E s t D) (positive : 0<scale)
    (b : Best (exactH E t scale) scale true st.queue u) :
    u.g=n ∧ Chain E s st.history u ∧ OptimalNode E s t D u := by
  have m := minimum_interval iv ret opt positive b.least
  obtain ⟨v,hv,gv,y⟩ := a.openPath
  have l := b.2 v hv
  rw [Before,m.key opt,y.key opt] at l
  have high := a.cap u b.1
  have cmp : v.g≤u.g := l.resolve_left (Nat.lt_irrefl _) |>.2
  have eq : u.g=n := by omega
  exact ⟨eq,a.direct _ b.1 eq,m⟩

variable [DecidableEq X]

theorem child_ready (enum : Enumerates E next) (iv : Inv E s t st)
    (opt : Exact E s t D) (member : u∈st.queue) (other : u.x≠t)
    (old : Chain E s st.history u) (middle : OptimalNode E s t D u) :
    ∃ v∈(expand next st u).queue, v.g=u.g+1 ∧ OptimalNode E s t D v := by
  obtain ⟨p,d,r,e⟩ := middle
  have pos : 0<d := by
    cases r with
    | root => exact False.elim (other rfl)
    | snoc => omega
  obtain ⟨y,k,step,path,dist⟩ := split_first r pos
  have after := after_expand enum iv member other
  have kn := after.children u (List.mem_cons_self _ _) y step
  have min : ∀ v : Node X, Walk E s v.g v.x → v.x=y → u.g+1≤v.g := by
    intro v w vy
    rw [vy] at w
    have := opt.2 _ (w.join path)
    omega
  rcases kn with ⟨v,hv,vy,_⟩|⟨v,hv,vy,upper⟩
  · have lower := min v (after.pastOk _ hv) vy
    rcases List.mem_cons.mp hv with rfl|h
    · omega
    have := old.earlier _ h
    omega
  have w := after.queueOk.1 v hv
  have lower := min v w vy
  exact ⟨v,hv,Nat.le_antisymm upper lower,w,k,by rw [vy]; exact path,by omega⟩

theorem ready_trace (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (positive : 0<scale)
    (tr : Trace next (exactH E t scale) scale s t true n st) :
    Ready E s t D n st := by
  induction tr with
  | start => exact ready_start opt
  | @step n st u prior best other ih =>
    have iv := prior.inv enum
    obtain ⟨g,path,m⟩ := ih.selected iv ret opt positive best
    constructor
    · intro v hv
      rcases generated enum hv with h|⟨_,eq⟩
      · exact Nat.le.step (ih.cap _ h)
      omega
    · intro v hv gv
      rcases generated enum hv with h|⟨e,eq⟩
      · have := ih.cap _ h
        omega
      exact .child path e eq
    obtain ⟨v,hv,eq,hit⟩ := child_ready enum iv opt best.1 other path m
    exact ⟨v,hv,by omega,hit⟩

theorem deep_exact (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (positive : 0<scale)
    (done : Done next (exactH E t scale) scale s t true n st u) :
    n=D ∧ u.g=D ∧ Chain E s st.history u := by
  have ready := ready_trace enum ret opt positive done.path
  obtain ⟨g,direct,_⟩ := ready.selected (done.path.inv enum) ret opt positive done.chosen
  have last := done.optimal enum (admissible_exact E t scale) positive
  have eq := Nat.le_antisymm (last.2 _ opt.1) (opt.2 _ last.1)
  exact ⟨g.symm.trans eq,eq,direct⟩

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.deep_exact
