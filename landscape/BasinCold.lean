/-
SPDX-License-Identifier: MIT
固定权重 A/B 的低温薄层统一界。额外保留 (2n³+1) 因子，允许合并全部可能位移。
-/
import BasinColdSize
namespace Geo.Basin.Cold
set_option maxHeartbeats 1500000
variable {X Y u j t b n L A B d h : Nat}

theorem chunk_small (large : 128≤L)
    (cold : A*A*(2^26*n)≤B*B*L) :
    2*chunk n L*(16*A)^2≤B^2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<L by omega)
  have size : chunk n L*L≤4096*n := Nat.div_mul_le_self _ _
  calc
    L*(2*chunk n L*(16*A)^2)
        = A*A*((2*16*16)*(chunk n L*L)) := by rw [Nat.pow_two]; ac_rfl
    _ ≤ A*A*((2*16*16)*(4096*n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
    _ ≤ A*A*(2^26*n) := by
      rw [←Nat.mul_assoc (2*16*16)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n (by decide))
    _ ≤ B*B*L := cold
    _ = L*B^2 := by rw [Nat.pow_two]; ac_rfl

theorem first_rate (large : 128≤L) (lower : 2^L≤n)
    (cold : A*A*(2^26*n)≤B*B*L) : 2^(L/4)*(16*A)≤B := by
  have square : (2^(L/4)*(16*A))^2 ≤ B^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<L by omega)
    calc
      L*(2^(L/4)*(16*A))^2
          = A*A*((16*16)*(2^(2*(L/4))*L)) := by
            rw [Nat.pow_two,Nat.two_mul,Nat.pow_add]
            ac_rfl
      _ ≤ A*A*((16*16)*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (fit large lower))
      _ ≤ A*A*(2^26*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
      _ ≤ B*B*L := cold
      _ = L*B^2 := by rw [Nat.pow_two]; ac_rfl
  by_cases low : 2^(L/4)*(16*A)≤B
  · exact low
  have fail := Nat.le_trans (Nat.pow_le_pow_left (Nat.lt_of_not_le low) 2) square
  rw [Nat.pow_two,Nat.pow_two,Nat.succ_mul,Nat.mul_succ] at fail
  omega

theorem root_charge (large : 128≤L) (lower : 2^L≤n)
    (cold : A*A*(2^26*n)≤B*B*L) (pos : 0<B) (j : Nat) :
    ball (n*n) j*(16*A)^(2*j) ≤ 2^(groups n L)*B^(2*j) := by
  have a := first_rate large lower cold
  have b : 16*A≤B := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) a
  rw [Nat.pow_mul,Nat.pow_mul B]
  exact discounted (chunk_small large cold) (Nat.pow_pos pos) (Nat.pow_le_pow_left b _)
    (chunks large lower) j


theorem spare (large : 128≤L) (lower : 2^L≤n) (upper : n<2^(L+1)) (left : n/2-1≤d) :
    (2*n*n*n+1)*2^(n*L/16)*2^(groups n L) ≤ 2^(L/4*d) := by
  have a := Nat.mul_le_mul_right (2^(groups n L))
    (Nat.mul_le_mul_right (2^(n*L/16)) (layers upper))
  rw [←Nat.pow_add,←Nat.pow_add] at a
  exact Nat.le_trans a (Nat.pow_le_pow_right (by decide) (reserve large lower left))

theorem combine (large : 128≤L) (lower : 2^L≤n) (upper : n<2^(L+1))
    (cold : A*A*(2^26*n)≤B*B*L) (pos : 0<B) (left : n/2-1≤d)
    (j : Nat) (split : d+2*j=h) :
    (2*n*n*n+1)*2^(n*L/16)*(16^h*ball (n*n) j)*A^h≤B^h := by
  let f := (2*n*n*n+1)*2^(n*L/16)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=2) (n:=groups n L) (by decide))
  have tail := root_charge large lower cold pos j
  have head : f*2^(groups n L)*(16*A)^d≤B^d := by
    have cap := Nat.mul_le_mul_right ((16*A)^d) (spare large lower upper left)
    rw [Nat.pow_mul,←Nat.mul_pow] at cap
    exact Nat.le_trans cap (Nat.pow_le_pow_left (first_rate large lower cold) _)
  calc
    2^(groups n L)*(f*(16^h*ball (n*n) j)*A^h)
        = (f*2^(groups n L)*(16*A)^d)*(ball (n*n) j*(16*A)^(2*j)) := by
          rw [←split,Nat.pow_add,Nat.pow_add A,Nat.mul_pow,Nat.mul_pow]
          ac_rfl
    _ ≤ B^d*(2^(groups n L)*B^(2*j)) := Nat.mul_le_mul head tail
    _ = 2^(groups n L)*B^h := by rw [←split,Nat.pow_add B]; ac_rfl

end Geo.Basin.Cold
namespace Geo.Basin
set_option maxHeartbeats 1500000

theorem cold_slice {n L A B h : Nat} (large : 128≤L) (lower : 2^L≤n)
    (upper : n<2^(L+1)) (cold : A*A*(2^26*n)≤B*B*L) (far : n/2-1≤h) :
    (2*n*n*n+1)*2^(n*L/16)*(16^h*ball (n*n) ((h-(n/2-1))/2))*A^h≤B^h := by
  rcases Nat.eq_zero_or_pos B with zero|pos
  · subst B
    have high := Cold.large_n large lower
    have e := Cold.first_rate large lower cold
    have hA : A=0 := by
      have z : 16*A≤0 := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) e
      omega
    rw [hA,Nat.zero_pow (show 0<h by omega),Nat.mul_zero]
    exact Nat.le_refl _
  let j := (h-(n/2-1))/2
  let d := h-2*j
  exact Cold.combine large lower upper cold pos (d:=d) (by dsimp only [d,j]; omega)
    j (by dsimp only [d,j]; omega)

#print axioms cold_slice
end Geo.Basin
