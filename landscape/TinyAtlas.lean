/-
SPDX-License-Identifier: MIT
三循环盘至标准目标的最短路区间精确体积，计入两个端点。
Pascal 表 lane a b 为二项式 (a+b 取 a)。五阶结果为 20 个峰顶，198 个区间盘。
-/
import TinyInterval
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Breadth

def peaks (n : Nat) := lane (n-2) (n-2)
def arms (n : Nat) := lane (n-1) (n-1)-1
def boards (n : Nat) := 2*arms n+3*peaks n

theorem dims (big : 3≤n) (start : x.2=(rowGoal n).2) :
    x.2.1=↑(n-2:Nat)+2 ∧ x.2.2=↑(n-2:Nat)+2 := by
  rw [start];simp only [rowGoal];omega

theorem count_summit (big : 3≤n) : Count (summit (n:=n)) (peaks n) := by
  have d := dims big (corner big)
  exact ray_count true (solved big).1 d.1 d.2

theorem count_arm (big : 3≤n) (ok : Filled n x) (start : x.2=(rowGoal n).2) :
    Count (Ray false x) (arms n) := by
  have d := dims big start
  have h := ray_count false ok d.1 d.2
  rw [width,show n-2+1=n-1 by omega] at h
  exact h

theorem arm_bound (big : 3≤n) (start : x.2=(rowGoal n).2)
    (a : Ray false x y) : ∃ k, Walk (RealEdge n) x k y ∧ k≤D n := by
  obtain ⟨spot,_,k,p,cost⟩ := a
  rw [start] at cost
  refine ⟨k,p,?_⟩
  simp only [Quad,level,D,rowGoal] at spot cost ⊢
  omega

theorem count_ends (big : 3≤n) : Count (Ends (n:=n)) (arms n+arms n) := by
  have a := count_arm big (solved big).1 (corner big)
  have b := count_arm big (goal_full (by omega)) rfl
  apply a.union b
  intro y pre post
  obtain ⟨k,p,c⟩ := arm_bound big (corner big) pre
  obtain ⟨l,q,d⟩ := arm_bound big rfl post
  have lower := (exact_solution big).2 _ (p.join (reverse_path q))
  omega

theorem count_middle (big : 3≤n) :
    Count (Middle (n:=n)) (peaks n+(peaks n+peaks n)) := by
  have a := count_summit big
  have m1 := a.map lap1 (fun _ _ p q => (injections big p q).1)
  have m2 := a.map lap2 (fun _ _ p q => (injections big p q).2.1)
  have m3 := a.map lap3 (fun _ _ p q => (injections big p q).2.2)
  apply m1.union (m2.union m3 ?_) ?_
  · rintro y ⟨u,_,rfl⟩ ⟨v,_,eq⟩
    have no : ((2,1):XY)=(1,1) := congrArg Prod.snd eq
    contradiction
  rintro y ⟨u,_,rfl⟩ (⟨v,_,eq⟩|⟨v,_,eq⟩)
  · have no : ((1,1):XY)=(1,2) := congrArg Prod.snd eq
    contradiction
  have no : ((2,1):XY)=(1,2) := congrArg Prod.snd eq
  contradiction

theorem disjoint (a : Ends x) (b : Middle x) : False := by
  have high : Quad x.2 := a.elim (fun h => h.1) (fun h => h.1)
  rcases b with ⟨u,_,rfl⟩|⟨u,_,rfl⟩|⟨u,_,rfl⟩
  · change Quad (1,2) at high
    simp [Quad] at high
  · change Quad (1,1) at high
    simp [Quad] at high
  change Quad (2,1) at high
  simp [Quad] at high

theorem exact_interval (big : 3≤n) : Count (Interval (n:=n)) (boards n) := by
  have h := (count_ends big).union (count_middle big) (fun _ => disjoint)
  rw [boards,show 2*arms n+3*peaks n=arms n+arms n+(peaks n+(peaks n+peaks n)) by omega]
  exact h.matching fun _ => interval_iff big

theorem size_five : Count (nearest (n:=5)) 8 ∧ Count (summit (n:=5)) 20 ∧
    Count (Interval (n:=5)) 198 := by
  have a : peaks 5=20 := by simp [peaks,lane]
  have b : boards 5=198 := by simp [boards,arms,peaks,lane]
  rw [←a,←b]
  exact ⟨⟨board8 _,eight (by decide)⟩,count_summit (by decide),exact_interval (by decide)⟩

#print axioms exact_interval
#print axioms size_five
end Geo.Basin.Tiny
