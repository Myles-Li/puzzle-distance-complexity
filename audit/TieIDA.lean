-- SPDX-License-Identifier: MIT
-- 精确估价 IDA* 首轮展开记录就是单条最短路的非终点，不受开启路径消环与否影响。
import TieIDAForest
import TieResults
import TieStop
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.IDAStar.Perfect
open AStar.Tie Relative
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {scale D k d n : Nat} {prune : Bool} {u v : Frame X} {l : List (Frame X)}

theorem Route.walk (p : Route E u l v) : Walk E u.x l.length v.x := by
  induction p with
  | done => exact .root
  | step e _ ih => exact Walk.cons e ih

theorem Route.mark (p : Route E u l v) (m : x∈l.map Frame.x) :
    ∃ d, Walk E x d v.x ∧ u.g+d≤v.g := by
  induction p with
  | done => cases m
  | step e r ih =>
    rcases List.mem_cons.mp m with rfl|old
    · have all := Route.step e r
      exact ⟨_,all.walk,Nat.le_of_eq all.size⟩
    obtain ⟨d,w,h⟩ := ih old
    simp only [child] at h
    exact ⟨d,w,by omega⟩

theorem Route.unique (p : Route E u l v) (pre : Walk E s u.g u.x)
    (low : ∀ k, Walk E s k v.x → v.g≤k) : Distinct (l.map Frame.x) := by
  induction p with
  | done => exact True.intro
  | step e r ih =>
    refine ⟨?_,ih (.snoc pre e) low⟩
    intro m
    obtain ⟨d,w,h⟩ := r.mark m
    have := low _ (pre.join w)
    simp only [child] at h
    omega

variable [DecidableEq X]

theorem direct (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale) (prune : Bool) (fuel : Nat) :
    ∃ r, IDAStar.run next (exactH E t scale) scale s t prune (fuel+1)=some r ∧
      r.last=none ∧ r.threshold=scale*D ∧ r.goal.x=t ∧ r.goal.g=D ∧
      Route E (root s) r.finalLog r.goal ∧ r.finalLog.length=D ∧
      cardinal (r.finalLog.map Frame.x)=D := by
  have start : Good E s (root s) := ⟨.root,by intro _ h; cases h⟩
  have live : Fits E t D (root s) := ⟨D,opt.1,Nat.zero_add _⟩
  have room : D<(root s).g+(scale*D+1) := by
    have bound := Nat.mul_le_mul_right D pos
    simp only [Nat.one_mul] at bound
    omega
  obtain ⟨w,l,out,path,goal,length⟩ := follows enum ret opt pos prune _ room start live
  have first : IDAStar.trial next (exactH E t scale) scale s t prune (scale*D)=.solved w l := out
  have size : l.length=D := by
    have h := path.size
    rw [length] at h
    simpa [root] using h
  have clean := path.unique start.1 (by rw [goal,length]; exact opt.2)
  refine ⟨⟨w,scale*D,none,l⟩,?_,rfl,rfl,goal,length,path,size,?_⟩
  · simp [IDAStar.run,iterate,exact_root opt scale,first]
  change cardinal (l.map Frame.x)=D
  rw [cardinal_distinct clean,List.length_map,size]

end OptimalSearch.IDAStar.Perfect
#print axioms OptimalSearch.IDAStar.Perfect.direct
