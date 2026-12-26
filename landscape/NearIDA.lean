/-
SPDX-License-Identifier: MIT
当严格低估量小于次优解的最小超额，阈值为最优解长的一轮只能展开一条最短路径。
在这之前的最后一个失败阈值，去重后的展开集恰为最短路区间去掉目标。
-/
import NearBest
import TieIDA
open OptimalSearch OptimalSearch.AStar.Tie
namespace Geo.Near
set_option maxHeartbeats 1250000
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {H : X → Nat} {D L a b k r : Nat}
open OptimalSearch.IDAStar OptimalSearch.IDAStar.Perfect
variable {prune : Bool} {u v : Frame X} {log : List (Frame X)} {T : Nat}

def GoodLog (P : Frame X → Prop) : Result X → Prop
  | .solved _ l => ∀ u∈l, P u
  | .failed _ l => ∀ u∈l, P u

theorem good_forest {P : Frame X → Prop} {visit : Frame X → Result X}
    {xs : List (Frame X)} (each : ∀ u∈xs, GoodLog P (visit u)) :
    GoodLog P (forest visit xs) := by
  induction xs with
  | nil => intro u mem;cases mem
  | cons u us ih =>
    have left := each u (by simp)
    have right := ih (fun v hv => each v (List.mem_cons_of_mem _ hv))
    rw [forest]
    cases e : visit u with
    | solved w l => rw [e] at left;exact left
    | failed b l =>
      rw [e] at left
      cases h : forest visit us with
      | solved w r =>
        rw [h] at right
        intro v hv
        exact (mem_both _ _ _).mp hv |>.elim (left v) (right v)
      | failed c r =>
        rw [h] at right
        intro v hv
        exact (mem_both _ _ _).mp hv |>.elim (left v) (right v)

variable [DecidableEq X]

theorem good_log (enum : Enumerates E next) (p : Walk E s u.g u.x)
    (H : X → Nat) (L T : Nat) (t : X) (prune : Bool) (fuel : Nat) :
    GoodLog (fun v => Walk E s v.g v.x) (visit next H L T t prune fuel u) := by
  induction fuel generalizing u with
  | zero => intro v hv;cases hv
  | succ fuel ih =>
    rw [visit]
    split
    · intro v hv;cases hv
    split
    · intro v hv;cases hv
    have good : GoodLog (fun v => Walk E s v.g v.x)
        (forest (visit next H L T t prune fuel) (sons next prune u)) := by
      apply good_forest
      intro v hv
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp hv
      exact ih (.snoc p ((enum _ y).mp (List.mem_filter.mp m).1))
    cases e : forest (visit next H L T t prune fuel) (sons next prune u) <;>
      rw [e] at good <;>
      intro v hv <;>
      rcases List.mem_cons.mp hv with rfl|w <;> first | exact p | exact good _ w

theorem first_set (enum : Enumerates E next) (ret : Returns E s t)
    (pos : 0<L) (skip : Gap E s t D r)
    (near : Close E s t H L r) (low : Along E s t H L D)
    (failed : trial next H L s t prune T=.failed (some (L*D)) log)
    (x : X) : x∈log.map Frame.x ↔ Between E s t D x ∧ x≠t := by
  have ok := trial_spec enum pos H s t prune T
  rw [failed] at ok
  change Failure next H L T t prune [root s] (some (L*D)) log at ok
  have good : GoodLog (fun v => Walk E s v.g v.x) (trial next H L s t prune T) :=
    good_log enum (u:=root s) .root H L T t prune _
  rw [failed] at good
  constructor
  · intro m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    obtain ⟨ne,h⟩ := ok.normal v mv
    have p := good v mv
    have j := ok.greater _ rfl
    obtain ⟨b,q,eq⟩ := fitted ret skip near p (Nat.le_trans h (Nat.le_of_lt j))
    exact ⟨⟨_,_,p,q,eq⟩,ne⟩
  rintro ⟨⟨a,b,w,q,eq⟩,ne⟩
  have long : 0<b := by
    cases q with
    | root => exact False.elim (ne rfl)
    | snoc => omega
  obtain ⟨v,hv,same,_⟩ := failed_expands enum pos failed
    (fun _ e => Nat.le_of_eq (Option.some.inj e)) (low.path w q eq long)
  exact List.mem_map.mpr ⟨v,hv,same⟩

theorem direct (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (skip : Gap E s t D r)
    (near : Close E s t H L r) (adm : Admissible E H L t)
    (prune : Bool) (fuel : Nat) (room : D<u.g+fuel)
    (a : Good E s u) (hit : Fits E t D u) :
    ∃ w l, visit next H L (L*D) t prune fuel u=.solved w l ∧
      Route E u l w ∧ w.x=t ∧ w.g=D := by
  induction fuel generalizing u with
  | zero => obtain ⟨d,_,eq⟩ := hit; omega
  | succ fuel ih =>
    have ok : key H L u≤L*D := by
      obtain ⟨d,z,eq⟩ := hit
      rw [key,←eq,Nat.mul_add]
      exact Nat.add_le_add_left (adm _ _ z) _
    rw [visit,if_neg (Nat.not_lt_of_le ok)]
    by_cases goal : u.x=t
    · have p := a.1
      rw [goal] at p
      have := opt.2 _ p
      obtain ⟨d,_,eq⟩ := hit
      exact ⟨u,[],by rw [if_pos goal],.done _,goal,by omega⟩
    rw [if_neg goal]
    let process := visit next H L (L*D) t prune fuel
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
    have high : L*D<key H L (child u y) :=
      Nat.lt_of_not_ge (fun price => missed (fitted ret skip near good.1 price))

    change ∃ a, visit next H L (L*D) t prune fuel (child u y)=.failed a []
    cases fuel <;> simp [visit,high]

#print axioms first_set
#print axioms direct
end Geo.Near

