-- SPDX-License-Identifier: MIT
-- 任意最小键 A*。历史记录的键不超过队列键，严格松弛保证没有重复展开。
import MDTrail
import TieChain
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace OptimalSearch.MD
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {D C T k d n r g : Nat}

open AStar
variable [DecidableEq X] {st : State X} {u v : Node X}

theorem new_floor (enum : Enumerates E next) (step : UnitStep E h)
    (least : Minimum h 1 st.queue u) (hv : v∈(expand next st u).queue) :
    score h 1 u≤score h 1 v := by
  rcases Tie.generated enum hv with old|⟨e,g⟩
  · exact least.2 v old
  have := step e
  unfold score
  omega

theorem order (enum : Enumerates E next) (step : UnitStep E h)
    (tr : PrefixRun next h 1 s t n st) :
    ∀ v∈st.history, ∀ u∈st.queue, score h 1 v≤score h 1 u := by
  induction tr with
  | initRun => intro v hv; contradiction
  | step _ best _ ih =>
    intro v hv u hu
    have high := new_floor enum step best hu
    rcases List.mem_cons.mp hv with rfl|old
    · exact high
    exact Nat.le_trans (ih _ old _ best.1) high

theorem no_reopen (enum : Enumerates E next) (step : UnitStep E h)
    (tr : PrefixRun next h 1 s t n st) :
    Distinct (st.history.map Node.x) ∧ st.history.length=n := by
  induction tr with
  | initRun => exact ⟨True.intro,rfl⟩
  | @step n st u prior best _ ih =>
    refine ⟨⟨?_,ih.1⟩,congrArg Nat.succ ih.2⟩
    intro dup
    obtain ⟨v,hv,e⟩ := List.mem_map.mp dup
    have bound := order enum step prior _ hv _ best.1
    unfold score at bound
    rw [e] at bound
    exact (run_inv enum prior).queueOk.2.1 u best.1 ⟨v,hv,e,by omega⟩

def Low (h : X → Nat) (C : Nat) (st : State X) :=
  ∀ v∈st.history, score h 1 v<C

def Cut (next : X → List X) (h : X → Nat) (s t : X) (D n : Nat) (st : State X) :=
  PrefixRun next h 1 s t n st ∧ Above h 1 D st.queue ∧ Low h D st

theorem cut_of_above (enum : Enumerates E next) (step : UnitStep E h)
    (tr : PrefixRun next h 1 s t n st) (above : Above h 1 D st.queue) :
    ∃ m first late, Cut next h s t D m first ∧
      st.history=late++first.history ∧ (∀ v∈late, D≤score h 1 v) := by
  induction tr with
  | initRun =>
    exact ⟨_,_,[],⟨.initRun,above,by intro _ hv; contradiction⟩,rfl,by simp⟩
  | @step n st u prior best more ih =>
    by_cases high : D≤score h 1 u
    · have before : Above h 1 D st.queue := by
        intro v hv
        rw [Nat.one_mul]
        exact Nat.le_trans high (best.2 v hv)
      obtain ⟨m,f,ls,a,b,c⟩ := ih before
      refine ⟨m,f,u::ls,a,congrArg (List.cons u) b,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl|old
      · exact high
      exact c _ old
    refine ⟨_,_,[],⟨.step prior best more,above,?_⟩,rfl,by simp⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|old
    · exact Nat.lt_of_not_ge high
    exact Nat.lt_of_le_of_lt (order enum step prior _ old _ best.1) (Nat.lt_of_not_ge high)

theorem cut_logs (enum : Enumerates E next) (step : UnitStep E h)
    (cost : D=h s+2*r) (cut : Cut next h s t D n st) :
    Logs (Budget E h s r) (st.history.map Node.x) ∧
      Distinct (st.history.map Node.x) ∧ st.history.length=n := by
  refine ⟨?_,no_reopen enum step cut.1⟩
  have iv := run_inv enum cut.1
  intro x
  rw [budget_iff step cost]
  constructor
  · intro hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    have small := cut.2.2 v hv
    unfold score at small
    exact ⟨_,strict_of_cost step (iv.pastOk _ hv) (by omega)⟩
  rintro ⟨k,p⟩
  obtain ⟨v,hv,e,_⟩ := expanded iv cut.2.1 p
  exact List.mem_map.mpr ⟨v,hv,e⟩

end OptimalSearch.MD
#print axioms OptimalSearch.MD.cut_of_above
#print axioms OptimalSearch.MD.cut_logs
