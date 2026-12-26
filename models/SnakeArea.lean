-- SPDX-License-Identifier: MIT
-- 在给定的新边长上调节判定阈值，允许随面积增长。与电路真值无关。
import SnakeFinish
import MDFinal
namespace MDFlow.Input.Area
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair Snake
open OptimalSearch.Sliding.Hard (Filled)
set_option maxHeartbeats 1400000
set_option maxRecDepth 3400
variable {cs : Raw} {N c : Nat}

def newSide (cs : Raw) := 4*Sharp.side cs

theorem side_bounds (cs : Raw) (h : Three cs) :
    7020≤newSide cs ∧ newSide cs≤14688*cs.length+7020 := by
  have q := Sharp.reduction cs h
  unfold newSide
  omega

theorem large (cs : Raw) : 64≤newSide cs := by
  have q := MDGrid.raw_size cs
  unfold newSide Sharp.side
  omega

def backup (cs : Raw) := steps (Sharp.side cs) (Sharp.supplied cs)

theorem initial (cs : Raw) : Track (Sharp.start cs) (backup cs) (rowGoal (Sharp.side cs)) :=
  @track_steps (Sharp.side cs) (Sharp.start cs) (rowGoal (Sharp.side cs))
    (Sharp.supplied cs) (Sharp.supplied_ok cs).1

theorem size (cs : Raw) : (backup cs).length=Sharp.budget cs+2 :=
  (List.length_map (as:=Sharp.supplied cs)
    (f:=fun e : MDVisit.Cell × MDVisit.Cell => MDJoin.turn (Sharp.side cs) e.2)).trans
      (Sharp.supplied_ok cs).2

structure Answer (cs : Raw) (N c : Nat) (B : Normal N) (v : List Pos) : Prop where
  full : Filled N B
  corner_blank : B.2=corner N
  short : ∀ i, Geo.weight (rowGoal N) B i≤2
  supplied : Track B v (rowGoal N)
  length : v.length=Geo.score N B+2*(c/2+1)
  yes : Sat cs → Exact (RealEdge N) B (rowGoal N) (Geo.score N B+2*(c/2))
  no : ¬Sat cs → Exact (RealEdge N) B (rowGoal N) (Geo.score N B+2*(c/2+1))
  threshold : (∃ q, q≤Geo.score N B+c ∧ Walk (RealEdge N) B q (rowGoal N)) ↔ Sat cs

theorem by_ring (h : Three cs) (c : Nat) (R : Ring (sizes (Sharp.side cs) (c/2)) N 1) :
    Answer cs N c (output R (Sharp.start cs)) (Snake.emit R (backup cs)) := by
  have a := finish R (Sharp.filled cs) (Sharp.corner_blank cs) (Sharp.short cs) (initial cs) (size cs)
  have q : strict (Sharp.start cs) ↔ Sat cs := Sharp.yes_iff cs h
  exact ⟨a.full,a.corner_blank,a.short,a.backup,a.length,fun u => a.yes (q.mpr u),
    fun u => a.no (mt q.mp u),(a.threshold c rfl).trans q⟩

def fits (N c : Nat) := 256*(c/2)≤N*N

theorem fraction {a b : Nat} (p : 0<b) (h : 128*a≤b) (N : Nat) :
    fits N (a*(N*N)/b) := by
  let c := a*(N*N)/b
  have u : b*c≤a*(N*N) := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have t : 128*c≤N*N := by
    apply Nat.le_of_mul_le_mul_left _ p
    rw [← Nat.mul_assoc, Nat.mul_comm b, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 128 u)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h)
  change 256*(c/2)≤N*N
  omega

#print axioms fraction
#print axioms by_ring
end MDFlow.Input.Area
