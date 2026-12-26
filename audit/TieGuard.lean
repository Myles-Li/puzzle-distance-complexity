-- SPDX-License-Identifier: MIT
-- 显式保护队中目标的单次切换策略。以下只对精确估价调用它。
import TiePriority
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X : Type} {E : X → X → Prop} {s t x : X} {next : X → List X}
  {h : X → Nat} {scale D k d n r : Nat} {st : State X} {u v : Node X}

variable [DecidableEq X]

theorem Clear.not_mem (clear : Clear st t) : t ∉ st.queue.map Node.x := by
  intro hit
  obtain ⟨v,hv,e⟩ := List.mem_map.mp hit
  exact clear _ hv e

theorem Priority.bound (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale) {xs : List X}
    (far : FarList E s t D xs)
    (p : Priority next (exactH E t scale) scale s t n st)
    (least : Minimum (exactH E t scale) scale st.queue u) (goal : u.x=t) :
    D≤n ∧ n≤xs.length+1 := by
  have iv := run_inv enum p.ordinary
  have val := pop_optimal iv (admissible_exact E t scale) pos least goal
  have depth := opt.2 _ val.1
  have price := (chronological enum p.ordinary u least.1).1
  refine ⟨by omega,?_⟩
  cases p with
  | start => omega
  | @step n st v prior best reserved =>
    have iv := run_inv enum prior.ordinary
    obtain ⟨r,l⟩ := level_of_prefix enum ret opt pos prior.ordinary
    have clear : Clear st t := fun w hw goal =>
      reserved _ (l.goal_best iv opt ret hw goal scale) goal
    have past := l.all_far ((l.clear iv opt).mp clear)
      (past_interval enum ret opt pos prior.ordinary)
    have dis := past_no_repeat enum ret opt pos prior.ordinary
    have h : (st.history.map Node.x).length≤xs.length := length_le dis (fun x hx => (far.2 x).mpr (past x hx))
    rw [←cardinal_distinct dis,exact_count enum ret opt pos prior.ordinary] at h
    omega

def guarded (next : X → List X) (h : X → Nat) (scale : Nat) (t : X) :
    Nat → Nat → State X → Option (State X × Node X)
  | 0, _, _ => none
  | fuel+1, early, a =>
    match pick h scale (decide (early=0 ∨ t∈a.queue.map Node.x)) a.queue with
    | none => none
    | some u => if u.x=t then some (a,u)
      else guarded next h scale t fuel (early-1) (expand next a u)

theorem guarded_zero (next : X → List X) (h : X → Nat) (scale : Nat)
    (t : X) (fuel : Nat) (a : State X) :
    guarded next h scale t fuel 0 a = switched next h scale t fuel 0 a := by
  induction fuel generalizing a with
  | zero => rfl
  | succ fuel ih =>
    simp [guarded,switched,ih]
    cases pick h scale true a.queue <;> rfl

theorem guarded_runs (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale) {fuel : Nat} (early : Nat)
    (p : Priority next (exactH E t scale) scale s t n st)
    (room : remaining next s D st<fuel) :
    ∃ k f v, guarded next (exactH E t scale) scale t fuel early st=some (f,v) ∧
      Priority next (exactH E t scale) scale s t k f ∧
      Minimum (exactH E t scale) scale f.queue v ∧ v.x=t ∧ n≤k := by
  induction fuel generalizing n st early with
  | zero => omega
  | succ fuel ih =>
    have iv := run_inv enum p.ordinary
    have adm := admissible_exact E t scale
    let mode := decide (early=0 ∨ t∈st.queue.map Node.x)
    rcases choice (exactH E t scale) scale mode st.queue with empty|⟨u,picked,best⟩
    · obtain ⟨v,hv,_⟩ := nonempty iv adm opt.1
      rw [empty] at hv
      contradiction
    by_cases goal : u.x=t
    · exact ⟨_,st,u,by rw [guarded,picked]; simp [goal],p,best.least,goal,Nat.le_refl _⟩
    have clear : Clear st t := by
      intro v hv e
      have hit : t∈st.queue.map Node.x := List.mem_map.mpr ⟨v,hv,e⟩
      have deep : mode=true := by simp [mode,hit]
      rw [deep] at best
      obtain ⟨r,l⟩ := level_of_prefix enum ret opt pos p.ordinary
      have hg := l.highest iv opt ret pos best
      obtain ⟨_,b,q,len⟩ := minimum_interval iv ret opt pos best.least
      have small : r<D := by
        cases q with
        | root => contradiction
        | snoc => omega
      exact (l.clear iv opt).mpr small _ hv e
    have w := consumes enum iv adm pos opt.1 best.least
    obtain ⟨k,f,v,res,done,least,endpt,lo⟩ :=
      ih (early-1) (.step p best.least (fun a ha => clear _ ha.1)) (by omega)
    exact ⟨k,f,v,by rw [guarded,picked]; simp [goal,res],done,least,endpt,by omega⟩

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.guarded_runs
#print axioms OptimalSearch.AStar.Tie.Priority.bound
