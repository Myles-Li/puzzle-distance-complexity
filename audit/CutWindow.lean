-- SPDX-License-Identifier: MIT
-- 用正整数共同分母处理割线斜率。每个大指标只选一次截断位。
import CutCount
set_option maxHeartbeats 1500000
namespace LiteralLength
variable {F G : Field} {s u i j n d a b x : Nat}

theorem first_power (p : b≤a) (h : a≤b*2^d) : ∃ e, a≤b*2^e ∧ b*2^e≤2*a := by
  induction d with
  | zero => exact ⟨0,h,by simp;omega⟩
  | succ d ih =>
    by_cases q : a≤b*2^d
    · exact ih q
    exact ⟨d+1,h,by rw [Nat.pow_succ,←Nat.mul_assoc];omega⟩

theorem window (p : b≤a) (q : 0<b) : ∃ e, a≤b*2^e ∧ b*2^e≤2*a :=
  first_power (d:=a.log2+1) p
    (Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self) (Nat.le_mul_of_pos_left _ q))

theorem bill (positive : 0<b) (nonzero : 0<x)
    (h : ∀ j, j<i+1-4 →
      x≤4*(b*(det F G s u i j).natAbs) ∧ 4*(b*(det F G s u i j).natAbs)≤5*x) :
    i+1-4 ≤ 32*(count G i u+count F i s) := by
  by_cases small : i+1-4=0
  · rw [small];exact Nat.zero_le _
  have e := h 0 (by omega)
  have nz : 0<(det F G s u i 0).natAbs := by
    apply Nat.pos_of_ne_zero
    intro p
    have t : (det F G s u i 0).natAbs=0 := by omega
    rw [t,Nat.mul_zero] at e;omega
  have gross := Nat.le_mul_of_pos_right b nz
  obtain ⟨d,lo,hi⟩ := window (by omega : b≤4*x) positive
  apply cost_row (d:=d)
  intro j hj
  have piece := h j hj
  constructor
  · apply Nat.le_of_mul_le_mul_left _ positive
    rw [Nat.mul_left_comm b 2];omega
  apply Nat.le_of_mul_le_mul_left _ positive
  rw [Nat.mul_left_comm b 32];omega

end LiteralLength
#print axioms LiteralLength.bill
