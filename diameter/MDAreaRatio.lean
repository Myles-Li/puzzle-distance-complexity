-- SPDX-License-Identifier: MIT
-- 对外线与门内费用的精确多项式给出双边面积比。下面把变量写成总门数的二次式。
import MDColumnSpan
namespace MDGrid
open DirectedTRVB
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def predicted := 17*blocks N + 343*N.taps.seq.length + 164*N.clocks.seq.length +
  78 + 8*(crossings N).seq.length

theorem four_mul (p q a b : Nat) : p*a*(q*b)=(p*q)*(a*b) := by
  rw [Nat.mul_assoc,Nat.mul_left_comm a q,← Nat.mul_assoc]

theorem expand_width (a b : Nat) :
    (8*(a+b)+4)*(3*a+2*b+1) =
    24*(a*a)+40*(a*b)+16*(b*b)+20*a+16*b+4 := by
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  rw [four_mul 8 3 a a,four_mul 8 2 a b,four_mul 8 3 b a,four_mul 8 2 b b,
    Nat.mul_comm b a,← Nat.mul_assoc 4 3 a,← Nat.mul_assoc 4 2 b]
  omega

theorem expand_area (a b : Nat) :
    (136*(a+b)+123)*(136*(a+b)+123) =
    18496*(a*a)+36992*(a*b)+18496*(b*b)+33456*a+33456*b+15129 := by
  simp only [Nat.mul_add,Nat.add_mul]
  rw [four_mul 136 136 a a,four_mul 136 136 a b,four_mul 136 136 b a,
    four_mul 136 136 b b,Nat.mul_comm b a]
  omega

theorem predicted_bounds :
    let a := N.taps.seq.length
    let b := N.clocks.seq.length
    408*(a*a)+544*(a*b)+272*(b*b)+819*a+538*b+146 ≤ predicted N ∧
    predicted N ≤ 735*(a*a)+1116*(a*b)+508*(b*b)+1030*a+724*b+180 := by
  have h := (block_limits N).1
  have g := block_tight N
  have c := cross_count N
  rw [row_sum,pins_len] at h
  rw [row_sum,pins_len,square,width,gates,expand_width] at g
  rw [pins_len,square] at c
  unfold predicted
  omega

theorem predicted_area :
    25*predicted N ≤ (layout N).n*(layout N).n ∧
    (layout N).n*(layout N).n ≤ 68*predicted N := by
  have u := Nat.zero_le (N.taps.seq.length*N.taps.seq.length)
  have v := Nat.zero_le (N.clocks.seq.length*N.clocks.seq.length)
  have w := Nat.zero_le (N.taps.seq.length*N.clocks.seq.length)
  have n := tap_lt N N.guard
  obtain ⟨lo,hi⟩ := predicted_bounds N
  rw [size,expand_area]
  omega

theorem predicted_ratio (l : 2*N.clocks.seq.length≤N.taps.seq.length)
    (r : N.taps.seq.length≤3*N.clocks.seq.length) :
    28*predicted N ≤ (layout N).n*(layout N).n ∧
    (layout N).n*(layout N).n ≤ 56*predicted N := by
  have n := tap_lt N N.guard
  have a := Nat.mul_le_mul_left N.taps.seq.length l
  have b := Nat.mul_le_mul_right N.clocks.seq.length l
  have c := Nat.mul_le_mul_left N.taps.seq.length r
  have d := Nat.mul_le_mul_right N.clocks.seq.length r
  rw [Nat.mul_left_comm] at a c
  rw [Nat.mul_assoc] at b d
  obtain ⟨lo,hi⟩ := predicted_bounds N
  rw [size,expand_area]
  omega

end MDGrid
#print axioms MDGrid.predicted_bounds
#print axioms MDGrid.predicted_area
#print axioms MDGrid.predicted_ratio
