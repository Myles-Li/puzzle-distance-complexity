-- SPDX-License-Identifier: MIT
-- 若根启发值已等于最优长度的缩放值，查验候选时根无需扩展，IDA* 首轮成功。
import TieExact
import Verify
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

theorem exact_root (opt : Exact E s t D) (scale : Nat) :
    exactH E t scale s=scale*D := by
  have e := Relative.distance_exact opt.1
  have d := Nat.le_antisymm (e.2 _ opt.1) (opt.2 _ e.1)
  unfold exactH
  rw [d]

variable [DecidableEq X]

theorem zero_check (next : X → List X) (t : X) (fuel : Nat) (sat : h s=scale*D) :
    AStar.check next h scale D t (fuel+1) (init s)=some (true,init s) := by
  simp [AStar.check,init,AStar.pick,score,sat]

theorem zero_trial (next : X → List X) (t : X) (prune : Bool)
    (sat : h s=scale*D) (nonzero : 0<scale*D) :
    IDAStar.trial next h scale s t prune (scale*D-1)=.failed (some (scale*D)) [] := by
  have small : scale*D-1<scale*D := by omega
  unfold IDAStar.trial
  rw [IDAStar.visit]
  simp [IDAStar.key,IDAStar.root,sat,small]

theorem one_trial (enum : Enumerates E next) (adm : Admissible E h scale t)
    (positive : 0<scale) (opt : Exact E s t D) (sat : h s=scale*D)
    (prune : Bool) (fuel : Nat) :
    ∃ r, IDAStar.run next h scale s t prune (fuel+1)=some r ∧
      r.last=none ∧ r.threshold=scale*D ∧ r.goal.x=t ∧ r.goal.g=D := by
  cases e : IDAStar.trial next h scale s t prune (scale*D) with
  | failed limit log =>
    obtain ⟨_,_,a,b⟩ := IDAStar.advances enum adm positive opt.1 e
    omega
  | solved v log =>
    have spec := IDAStar.trial_spec enum positive h s t prune (scale*D)
    rw [e] at spec
    obtain ⟨goal,w,low⟩ := spec
    exact ⟨⟨v,scale*D,none,log⟩,by simp [IDAStar.run,IDAStar.iterate,sat,e],rfl,rfl,goal,
      Nat.le_antisymm (Nat.le_of_mul_le_mul_left low positive) (opt.2 _ w)⟩

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.zero_check
#print axioms OptimalSearch.AStar.Tie.zero_trial
#print axioms OptimalSearch.AStar.Tie.one_trial
