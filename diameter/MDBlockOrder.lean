-- SPDX-License-Identifier: MIT
-- 以原接线数给出块总数的双边二次界。
import MDRowSum
namespace MDGrid
open MDScene DirectedTRVB
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

theorem block_limits :
    2*mass (row N) (pins N).seq+2*(pins N).seq.length ≤ blocks N ∧
    blocks N ≤ 2*mass (row N) (pins N).seq+width N*(pins N).seq.length := by
  have lo (e) : 2*row N e+2 ≤ blockCost N e := by
    have k : row N e ≠ col N e false := span_ne N e
    unfold blockCost; omega
  have hi (e) : blockCost N e ≤ 2*row N e+width N := by
    have k := row_lt N e
    have h := col_lt N e false
    unfold blockCost; omega
  have u := mass.mono (pins N).seq lo
  have v := mass.mono (pins N).seq hi
  rw [mass.add,mass.muli,mass.const] at u v
  exact ⟨u,v⟩

theorem square (a b : Nat) :
    (3*a+2*b+1)*(3*a+2*b+1) =
    9*(a*a)+12*(a*b)+4*(b*b)+6*a+4*b+1 := by
  have u (p q x y : Nat) : p*x*(q*y)=(p*q)*(x*y) := by
    rw [Nat.mul_assoc,Nat.mul_left_comm x q,← Nat.mul_assoc]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  rw [u 3 3 a a,u 3 2 a b,u 2 3 b a,u 2 2 b b,Nat.mul_comm b a]
  omega

theorem block_order :
    8*((pins N).seq.length*(pins N).seq.length) ≤ 3*blocks N ∧
    blocks N ≤ 8*((pins N).seq.length*(pins N).seq.length) := by
  have r : width N ≤ 4*((pins N).seq.length) := by
    rw [pins_len,width,gates]; omega
  have q := Nat.mul_le_mul_right (pins N).seq.length r
  rw [Nat.mul_assoc] at q
  have tpos := Nat.zero_le (N.taps.seq.length*N.taps.seq.length)
  have cpos := Nat.zero_le (N.clocks.seq.length*N.clocks.seq.length)
  have guard := tap_lt N N.guard
  have u : N.clocks.seq.length ≤ N.taps.seq.length*N.clocks.seq.length :=
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨s,t⟩ := block_limits N
  rw [row_sum,pins_len] at s t
  rw [pins_len,square] at q ⊢
  omega

end MDGrid
#print axioms MDGrid.block_order
