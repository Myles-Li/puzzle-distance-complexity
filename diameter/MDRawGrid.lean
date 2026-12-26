-- SPDX-License-Identifier: MIT
-- 原始整数变量名和重复文字均按出现计数，只有最后的线性上界使用每句至多三个文字。
import MDSize
import MDFCompile
namespace MDGrid
open MDFlow.Input
variable (cs : Raw)

theorem raw_size :
    (layout (net cs)).n = 1088*cs.join.length+408*cs.length+1755 := by
  obtain ⟨u,v,_⟩ := exact_size cs
  simp only [taps, clocks, names, List.length_map] at u v
  rw [size]
  omega

theorem raw_pins :
    (pins (net cs)).seq.length = 22*cs.join.length+8*cs.length+34 := by
  have t := (exact_size cs).2.2
  rw [names,List.length_map] at t
  rw [pins_len]
  exact t

theorem raw_bounds (h : Three cs) :
    408*cs.length+1755 ≤ (layout (net cs)).n ∧
    (layout (net cs)).n ≤ 3672*cs.length+1755 ∧
    (pins (net cs)).seq.length ≤ 74*cs.length+34 ∧
    (crossings (net cs)).seq.length+(pins (net cs)).seq.length ≤
      (74*cs.length+34)*(74*cs.length+34) := by
  have p : (pins (net cs)).seq.length ≤ 74*cs.length+34 := by
    rw [pins_len]; exact (linear h).2.2
  have q := names_size h
  rw [names,List.length_map] at q
  rw [raw_size]
  exact ⟨by omega,by omega,p,Nat.le_trans (cross_count _) (Nat.mul_le_mul p p)⟩

end MDGrid
#print axioms MDGrid.raw_size
#print axioms MDGrid.raw_pins
#print axioms MDGrid.raw_bounds
