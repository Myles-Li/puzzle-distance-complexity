-- SPDX-License-Identifier: MIT
import SlideCore

/-! 用两种棋色代替两坐标绝对差的奇偶性。 -/
namespace SlideCore.Lane

def color (s : Cell) := (s.1+s.2)%2

theorem color_lt (s : Cell) : color s < 2 := Nat.mod_lt _ (by decide)
theorem parity_one (a b : Nat) : ((a-b)+(b-a))%2 = (a+b)%2 := by
  by_cases e : a ≤ b
  · rw [Nat.sub_eq_zero_of_le e]; omega
  · rw [Nat.sub_eq_zero_of_le (show b ≤ a by omega)]; omega

theorem same_iff (s t : Cell) : sameColor s t ↔ color s = color t := by
  unfold sameColor dist color
  rw [Nat.add_assoc ((s.1-t.1)+(t.1-s.1)),Nat.add_mod,parity_one,parity_one]
  omega

theorem two_axes (s t : Cell) (p : ¬ sameColor s t) :
    (s.1%2 = t.1%2 ∧ s.2%2 ≠ t.2%2) ∨ (s.1%2 ≠ t.1%2 ∧ s.2%2 = t.2%2) := by
  rw [same_iff] at p
  unfold color at p
  omega

end SlideCore.Lane

