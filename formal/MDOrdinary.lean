-- SPDX-License-Identifier: MIT
-- 把接线网还原成标准单空格方盘，坐标旋转后空格始终以右下角为目标。
import MDConnect
import MDRealIff
namespace MDCalls
open MDFlow MDScene MDVisit MDJoin Parking Belt.Reversed OptimalSearch
set_option maxHeartbeats 1800000
variable {T C X : Type} {w : Wire T C} {s : Split w X} {L : Layout s}
  [DecidableEq T] [DecidableEq C] [DecidableEq X] {guard : T} {mounts : Node T C X → Mount}
  (e : DirectedTRVB.Enum (Units T C X)) (r : Ready L) (h : Installed L guard mounts)

theorem strict_implies (z : Root L)
    (sol : ∃ v t, Trail (0,0) v (0,0) ∧ Play false (shell (figure e r h).base) v t ∧ Settled t) :
    WidePossible s guard false := by
  obtain ⟨u,t,path,play,done⟩ :=
    shell_elim (figure_shield e r h z) (figure_first e r h z) sol
  exact extracted e r h (by rw [z.output,z.input]; exact path) play done

theorem routine (z : Root L) {b : Bool} (yes : WidePossible s guard b) :
    ∃ v t, Trail (0,0) v (0,0) ∧ Play true (shell (figure e r h).base) v t ∧ Settled t ∧
      v.length=amount (shell (figure e r h).base)+(if b then 2 else 0) := by
  obtain ⟨ρ,xs,valid,rfl⟩ := yes
  obtain ⟨v,t,tr,play,ok,len,scope⟩ := delivered e r h valid
  rw [z.output,z.input] at tr
  have clear : (0,0)∉(figure e r h).base.map Prod.fst :=
    fun m => (((figure_start e r h _).mp m).1.safe r z).1 rfl
  have safe : Avoid v := by
    intro x y m
    obtain ⟨i,a,b⟩ := scope x y m
    exact figure_safe e r h z i a b
  obtain ⟨a,p,d,q⟩ :=
    shell_intro clear (figure_first e r h z) (figure_last e r h z) tr play ok safe
  refine ⟨_,_,a,p,d,?_⟩
  rw [q,len,shell_amount]
  omega

theorem decision (z : Root L) :
    (∃ k, k≤amount (shell (figure e r h).base) ∧
      Walk (RealEdge L.n) (board L.n (shell (figure e r h).base)) k (rowGoal L.n)) ↔
    WidePossible s guard false := by
  constructor
  · exact fun p => strict_implies e r h z ((figure_board e r h z).decision.mp p)
  intro yes
  obtain ⟨v,t,a,b,c,d⟩ := routine e r h z yes
  exact ⟨v.length,by simpa using Nat.le_of_eq d,(figure_board e r h z).forward a b c⟩

end MDCalls
#print axioms MDCalls.decision
#print axioms MDCalls.routine

