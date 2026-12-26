-- SPDX-License-Identifier: MIT
-- 标准同键目标优先。精确估价时，队中一旦有目标就必已达到最小键。
import TieProfile
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X : Type} {E : X → X → Prop} {s t x : X} {next : X → List X}
  {h : X → Nat} {scale D k d n r : Nat} {st : State X} {u v : Node X}

def Clear (st : State X) (t : X) := ∀ v∈st.queue, v.x≠t

def Far (E : X → X → Prop) (s t : X) (D : Nat) (x : X) :=
  ∃ a b, Walk E s a x ∧ Walk E x b t ∧ a+b=D ∧ 2≤b

def FarList (E : X → X → Prop) (s t : X) (D : Nat) (xs : List X) :=
  Distinct xs ∧ ∀ x, x∈xs ↔ Far E s t D x

theorem Level.clear (l : Level E s t D r st) (iv : Inv E s t st)
    (opt : Exact E s t D) : Clear st t ↔ r<D := by
  constructor
  · intro h
    obtain ⟨v,hv,eq,_,d,p,len⟩ := l.best
    have ne := h v hv
    cases p with
    | root => contradiction
    | snoc => omega
  intro lt v hv e
  have p := iv.queueOk.1 _ hv
  rw [e] at p
  have := opt.2 _ p
  have := l.cap _ hv
  omega

theorem Level.all_far (l : Level E s t D r st) (lt : r<D)
    (on : ∀ v∈st.history, OptimalNode E s t D v) :
    ∀ x∈st.history.map Node.x, Far E s t D x := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨p,d,q,eq⟩ := on v hv
  have := l.past v hv
  exact ⟨_,d,p,q,eq,by omega⟩

theorem Level.goal_best (l : Level E s t D r st) (iv : Inv E s t st)
    (opt : Exact E s t D) (ret : Returns E s t)
    (hit : u∈st.queue) (goal : u.x=t) (scale : Nat) :
    Minimum (exactH E t scale) scale st.queue u := by
  have w := iv.queueOk.1 _ hit
  have low := opt.2 _ (show Walk E s u.g t from goal ▸ w)
  have high := Nat.le_trans (l.cap _ hit) l.le
  have touch : OptimalNode E s t D u := ⟨w,0,by rw [goal]; exact .root,by omega⟩
  refine ⟨hit,?_⟩
  intro v hv
  have p := iv.queueOk.1 _ hv
  obtain ⟨d,z⟩ := ret _ _ p
  rw [touch.key opt,key_exact]
  exact Nat.mul_le_mul_left _ (opt.2 _ (p.join (Relative.distance_exact z).1))

variable [DecidableEq X]

inductive Priority (next : X → List X) (h : X → Nat) (scale : Nat)
    (s t : X) : Nat → State X → Prop where
  | start : Priority next h scale s t 0 (init s)
  | step {n : Nat} {st : State X} {u : Node X}
      (prior : Priority next h scale s t n st)
      (best : Minimum h scale st.queue u)
      (reserved : ∀ v, Minimum h scale st.queue v → v.x≠t) :
      Priority next h scale s t (n+1) (expand next st u)

theorem Priority.ordinary (p : Priority next h scale s t n st) :
    PrefixRun next h scale s t n st := by
  induction p with
  | start => exact .initRun
  | step _ best reserved ih => exact .step ih best (reserved _ best)

theorem level_of_prefix (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale)
    (tr : PrefixRun next (exactH E t scale) scale s t n st) :
    ∃ r, Level E s t D r st := by
  induction tr with
  | initRun => exact ⟨_,level_start opt⟩
  | step prior best more ih =>
    obtain ⟨r,level⟩ := ih
    have iv := run_inv enum prior
    have mid := minimum_interval iv ret opt pos best
    obtain ⟨j,_,_,_,new⟩ := level.advance iv enum opt best.1 mid more
    exact ⟨j,new⟩

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.level_of_prefix
