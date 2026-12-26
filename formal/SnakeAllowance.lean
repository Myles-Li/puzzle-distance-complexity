-- SPDX-License-Identifier: MIT
-- 附加步数可以依赖输出盘的初始曼哈顿总距。沿空白边缘加框保持总距。
import SnakeArea
namespace MDFlow.Input.Allowance
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
open OptimalSearch.Sliding.Hard (Filled)
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
variable {cs : Raw}

theorem threshold (f : Nat → Nat) (h : Three cs) :
    let c := f (Sharp.budget cs)
    let t := c/2
    let N := Sharp.side cs+t
    let B := pad t (Sharp.start cs)
    let K := Geo.score N B + 2*t
    Filled N B ∧ B.2=corner N ∧ (∀ i, Geo.weight (rowGoal N) B i≤2) ∧
    Geo.score N B=Sharp.budget cs ∧
    Walk (RealEdge N) B (K+2) (rowGoal N) ∧
    (Exact (RealEdge N) B (rowGoal N) K ↔ Sat cs) ∧
    (Exact (RealEdge N) B (rowGoal N) (K+2) ↔ ¬Sat cs) ∧
    (Within B (f (Geo.score N B)) ↔ Sat cs) := by
  let t := f (Sharp.budget cs)/2
  have p := Sharp.filled cs
  have b := Sharp.corner_blank cs
  have y := Sharp.yes_iff cs h
  have g := gap t p b (Sharp.positive cs) (Sharp.upper cs)
  refine ⟨pad_full t p b,rfl,pad_short t _ 2 (Sharp.short cs),score _ _,g.1,
    g.2.1.trans y,g.2.2.trans (not_congr y),?_⟩
  rw [score]
  exact Sharp.constant cs _ h

#print axioms threshold
end MDFlow.Input.Allowance

