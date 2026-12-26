-- SPDX-License-Identifier: MIT
-- 依次试探后继时，过界候选的展开记录为空。第一个界内候选成功后不遍历剩余分支。
import TieIDAPath
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.IDAStar.Perfect
open AStar.Tie Relative
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {scale D k d n : Nat} {prune : Bool} {u v : Frame X} {l : List (Frame X)}

theorem forest_first {visit : Frame X → Result X} (xs : List (Frame X))
    (live : Frame X → Prop) (hit : ∃ v∈xs, live v)
    (done : Frame X → List (Frame X) → Prop)
    (each : ∀ v∈xs, (live v → ∃ w l, visit v=.solved w l ∧ done w l) ∧
      (¬live v → ∃ a, visit v=.failed a [])) :
    ∃ w l, forest visit xs=.solved w l ∧ done w l := by
  induction xs with
  | nil => obtain ⟨v,h,_⟩ := hit; cases h
  | cons v xs ih =>
    have one := each v (by simp)
    by_cases ok : live v
    · obtain ⟨w,l,run,e⟩ := one.1 ok
      exact ⟨w,l,by simp [forest,run],e⟩
    obtain ⟨a,bad⟩ := one.2 ok
    obtain ⟨z,hz,zgood⟩ := hit
    have rest := (List.mem_cons.mp hz).resolve_left (fun e => ok (e ▸ zgood))
    obtain ⟨w,l,run,e⟩ := ih ⟨z,rest,zgood⟩ (fun x hx => each x (List.mem_cons_of_mem _ hx))
    exact ⟨w,l,by simp [forest,bad,run,merge],e⟩

variable [DecidableEq X]

theorem cut_log (next : X → List X) (t : X) (prune : Bool) (fuel : Nat)
    (high : scale*D<key (exactH E t scale) scale u) :
    ∃ a, visit next (exactH E t scale) scale (scale*D) t prune fuel u=.failed a [] := by
  cases fuel <;> simp [visit,high]

theorem follows (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale) (prune : Bool)
    (fuel : Nat) (room : D<u.g+fuel)
    (a : Good E s u) (hit : Fits E t D u) :
    ∃ w l, visit next (exactH E t scale) scale (scale*D) t prune fuel u=.solved w l ∧
      Route E u l w ∧ w.x=t ∧ w.g=D := by
  induction fuel generalizing u with
  | zero => obtain ⟨d,_,eq⟩ := hit; omega
  | succ fuel ih =>
    have ok := (price_iff ret opt pos a).mpr hit
    rw [visit,if_neg (Nat.not_lt_of_le ok)]
    by_cases goal : u.x=t
    · have p := a.1
      rw [goal] at p
      have := opt.2 _ p
      obtain ⟨d,_,eq⟩ := hit
      exact ⟨u,[],by rw [if_pos goal],.done _,goal,by omega⟩
    rw [if_neg goal]
    let process := visit next (exactH E t scale) scale (scale*D) t prune fuel
    let finish := fun w l => Route E u (u::l) w ∧ w.x=t ∧ w.g=D
    suffices h : ∃ w l, forest process (sons next prune u)=.solved w l ∧ finish w l by
      obtain ⟨w,l,run,route,goal,depth⟩ := h
      exact ⟨w,u::l,by rw [run]; rfl,route,goal,depth⟩
    apply forest_first (sons next prune u) (Fits E t D) (has_next enum opt a hit goal prune)
    intro v hv
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp hv
    have e := (enum _ y).mp (List.mem_filter.mp m).1
    have good := a.child_ok e
    constructor
    · intro live
      obtain ⟨w,l,run,route,goal,depth⟩ :=
        ih (u:=child u y) (by simp only [child]; omega) good live
      exact ⟨w,l,run,.step e route,goal,depth⟩
    intro missed
    have high := mt (price_iff ret opt pos good).mp missed
    exact cut_log _ _ _ _ (Nat.lt_of_not_ge high)

end OptimalSearch.IDAStar.Perfect
#print axioms OptimalSearch.IDAStar.Perfect.follows
