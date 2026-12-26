/-
SPDX-License-Identifier: MIT
首阈值离成功恰差一个刻度时，失败后阈值只能跳到最优解长。
给出完整两轮运行与展开记录。保留同一盘在不同分支出现多次的实际日志。
-/
import NearIDA
open OptimalSearch OptimalSearch.AStar.Tie
namespace Geo.Near
set_option maxHeartbeats 1250000
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {H : X → Nat} {D L a b k r : Nat}
open OptimalSearch.IDAStar OptimalSearch.IDAStar.Perfect
variable [DecidableEq X] {prune : Bool} {u v : Frame X} {log : List (Frame X)} {T : Nat}

theorem two_trials (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<L) (skip : Gap E s t D r)
    (near : Close E s t H L r) (adm : Admissible E H L t) (low : Along E s t H L D)
    (initial : H s+1=L*D) (prune : Bool) (fuel : Nat) :
    ∃ old w l,
      IDAStar.trial next H L s t prune (H s)=.failed (some (L*D)) old ∧
      IDAStar.trial next H L s t prune (L*D)=.solved w l ∧
      IDAStar.run next H L s t prune (fuel+2)=some ⟨w,L*D,some ⟨H s,old⟩,l⟩ ∧
      (∀ x, x∈old.map Frame.x ↔ Between E s t D x ∧ x≠t) ∧
      Route E (root s) l w ∧ w.x=t ∧ w.g=D ∧ l.length=D ∧ Distinct (l.map Frame.x) := by
  cases q : IDAStar.trial next H L s t prune (H s) with
  | solved u xs =>
    have spec := trial_spec enum pos H s t prune (H s)
    rw [q] at spec
    obtain ⟨_,p,cheap⟩ := spec
    have := Nat.mul_le_mul_left L (opt.2 _ p)
    omega
  | failed limit old =>
    obtain ⟨j,e,up,cap⟩ := advances enum adm pos opt.1 q
    rw [e,show j=L*D by omega] at q
    have start : Good E s (root s) := ⟨.root,by intro _ h; cases h⟩
    have live : Fits E t D (root s) := ⟨D,opt.1,Nat.zero_add _⟩
    have room : D<(root s).g+(L*D+1) := by
      have bound := Nat.mul_le_mul_right D pos
      simp only [Nat.one_mul] at bound
      omega
    obtain ⟨w,l,out,path,goal,length⟩ := Near.direct enum ret opt skip near adm prune _ room start live
    have done : IDAStar.trial next H L s t prune (L*D)=.solved w l := out
    have size : l.length=D := by
      have h := path.size
      rw [length] at h
      simpa [root] using h
    have clean := path.unique start.1 (by rw [goal,length]; exact opt.2)
    exact ⟨old,w,l,by rw [e,show j=L*D by omega],done,by simp [IDAStar.run,iterate,q,done],
      first_set enum ret pos skip near low q,path,goal,length,size,clean⟩

#print axioms two_trials
end Geo.Near

