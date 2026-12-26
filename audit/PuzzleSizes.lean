-- SPDX-License-Identifier: MIT
-- 把两个真实棋盘的固定目标最坏距离接到统一阈值接口。
import SlideDiameter
import RectDiameter
import SizeAdvice
set_option maxHeartbeats 550000
namespace SizeGate
open Mode Threshold

noncomputable def slider (n : Nat) : Nat :=
  if h : 2≤n then Classical.choose (SlideCore.cubic h) else 0
noncomputable def loopover (n : Nat) : Nat :=
  if h : 2≤n then Classical.choose (Rect.linear_diameter h h) else 0

theorem slider_spec (n : Nat) (h : 2≤n) :
    SlideCore.MaxGoal n (slider n) ∧ n^3≤2^9*slider n ∧ slider n≤2^64*n^3 := by
  have e := Classical.choose_spec (SlideCore.cubic h)
  rw [slider,dif_pos h]
  exact ⟨e.1,e.2.2.1,e.2.2.2⟩

theorem loopover_spec (n : Nat) (h : 2≤n) :
    Rect.Diameter n n (loopover n) ∧ n^2≤2^1*loopover n ∧ loopover n≤2^11*n^2 := by
  have e := Classical.choose_spec (Rect.linear_diameter h h)
  rw [loopover,dif_pos h,Nat.pow_two]
  refine ⟨e.1,?_,?_⟩
  · have := e.2.2.1; omega
  exact Nat.le_trans e.2.2.2 (Nat.mul_le_mul_right _ (by decide))

theorem slider_true {n k : Nat} (h : 2≤n) :
    threshold slider n k ↔ SlideCore.Major n k := by
  have g := (slider_spec n h).1
  exact ⟨fun le A a w => (g.1 A a w).weaken le,SlideCore.max_i g⟩
theorem loopover_true {n k : Nat} (h : 2≤n) :
    threshold loopover n k ↔ Rect.Bounds n n k := by
  have g := (loopover_spec n h).1
  exact ⟨fun le p w => (g.1 p w).extend le,Rect.Diameter.le g⟩

-- 直接从具体串跳到棋步语义，非法串及 n<2 均拒绝。
theorem slider_gate (z : Tape) (u : Mode) :
    Gate (threshold slider) u z ↔ ∃ n k, 2≤n ∧ z=encode u n k ∧
       ∀ A a, SlideCore.Solvable n A a → SlideCore.Run n A id a (SlideCore.corner n) k := by
  rw [gate_spelling]
  constructor
  · rintro ⟨n,k,h,e,r⟩; exact ⟨n,k,h,e,(slider_true h).mp r⟩
  rintro ⟨n,k,h,e,r⟩; exact ⟨n,k,h,e,(slider_true h).mpr r⟩

theorem loopover_gate (z : Tape) (u : Mode) :
    Gate (threshold loopover) u z ↔ ∃ n k, 2≤n ∧ z=encode u n k ∧
       ∀ p : Rect.Board n n, Rect.Reachable p → Rect.Short k p := by
  rw [gate_spelling]
  constructor
  · rintro ⟨n,k,h,e,r⟩; exact ⟨n,k,h,e,(loopover_true h).mp r⟩
  rintro ⟨n,k,h,e,r⟩; exact ⟨n,k,h,e,(loopover_true h).mpr r⟩

theorem slider_growth : Lower slider 3 9 ∧ Upper slider 3 64 :=
  ⟨fun n h => (slider_spec n h).2.1,fun n h => (slider_spec n h).2.2⟩
theorem loopover_growth : Lower loopover 2 1 ∧ Upper loopover 2 11 :=
  ⟨fun n h => (loopover_spec n h).2.1,fun n h => (loopover_spec n h).2.2⟩

theorem slider_advice (m : Nat) :
    ∃ v : Bits, v.length ≤ 5032*width m ∧
      ∀ z : Tape, z.length=m → (readAdvice 3 9 64 v z=true ↔ Gate (threshold slider) unary z) := by
  obtain ⟨v,e,w⟩ := answer slider_growth.1 slider_growth.2 m
  exact ⟨v,e ▸ logarithmic 3 9 64 m,w⟩

theorem loopover_advice (m : Nat) :
    ∃ v : Bits, v.length ≤ 182*width m ∧
      ∀ z : Tape, z.length=m → (readAdvice 2 1 11 v z=true ↔ Gate (threshold loopover) unary z) := by
  obtain ⟨v,e,w⟩ := answer loopover_growth.1 loopover_growth.2 m
  exact ⟨v,e ▸ logarithmic 2 1 11 m,w⟩

end SizeGate
#print axioms SizeGate.slider_gate
#print axioms SizeGate.loopover_gate
#print axioms SizeGate.slider_advice
#print axioms SizeGate.loopover_advice
