/-
SPDX-License-Identifier: MIT
低温分界所需的整数取整、分组大小与幂次预算。
-/
import BasinWeights
namespace Geo.Basin.Cold
set_option maxHeartbeats 1500000
variable {X Y u j t b n L A B d h : Nat}

theorem little {j : Nat} (large : 3≤j) : 2*j+1≤2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases first : j=2
    · subst j
      decide
    have prior := ih (by omega)
    rw [Nat.pow_succ]
    omega

theorem fit (large : 128≤L) (lower : 2^L≤n) : 2^(2*(L/4))*L≤n := by
  have left : 2*(L/4)+L/2≤L := by omega
  have right : L≤2^(L/2) := Nat.le_trans (by omega) (little (show 3≤L/2 by omega))
  calc
    2^(2*(L/4))*L ≤ 2^(2*(L/4))*2^(L/2) := Nat.mul_le_mul_left _ right
    _ = 2^(2*(L/4)+L/2) := (Nat.pow_add ..).symm
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) left
    _ ≤ n := lower

theorem large_n (large : 128≤L) (lower : 2^L≤n) : 4096≤n :=
  Nat.le_trans (show 4096≤2^12 by decide)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) lower)

def chunk (n L : Nat) := (4096*n)/L
def groups (n L : Nat) := n*L/1024

theorem chunks (large : 128≤L) (lower : 2^L≤n) :
    n*n≤chunk n L * groups n L := by
  have t : L≤n := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    (fit large lower)
  have high := (Nat.div_lt_iff_lt_mul (show 0<L by omega)).mp
    (show 4096*n/L<chunk n L+1 from Nat.lt_succ_self _)
  rw [Nat.succ_mul (chunk n L) L] at high
  have a : 2048*n≤chunk n L*L := by omega
  have big := Nat.mul_le_mul_right L (large_n large lower)
  have b : n*L≤2048*groups n L := by unfold groups; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0<2048 by decide)
  calc
    2048*(n*n) = (2048*n)*n := (Nat.mul_assoc ..).symm
    _ ≤ chunk n L*L*n := Nat.mul_le_mul_right _ a
    _ = chunk n L*(n*L) := by ac_rfl
    _ ≤ chunk n L*(2048*groups n L) := Nat.mul_le_mul_left _ b
    _ = 2048*(chunk n L*groups n L) := by ac_rfl

theorem reserve (large : 128≤L) (lower : 2^L≤n) (left : n/2-1≤d) :
    (3*L+5)+n*L/16+groups n L≤L/4*d := by
  have big := large_n large lower
  have prod := Nat.mul_le_mul_right L big
  have scale := Nat.mul_le_mul (show n≤3*d by omega) (show L≤5*(L/4) by omega)
  rw [Nat.mul_mul_mul_comm,Nat.mul_comm d] at scale
  unfold groups
  omega

theorem layers (upper : n<2^(L+1)) : 2*n*n*n+1≤2^(3*L+5) := by
  have cube := Nat.pow_le_pow_left (Nat.le_of_lt upper) 3
  rw [←Nat.pow_mul] at cube
  have plus := Nat.pow_pos (a:=2) (n:=(L+1)*3) (by decide)
  rw [show 3*L+5=(L+1)*3+2 by omega,Nat.pow_add]
  rw [show n^3=n*n*n by rw [Nat.pow_succ,Nat.pow_two]] at cube
  rw [Nat.mul_assoc 2 n n,Nat.mul_assoc]
  omega

#print axioms chunks
#print axioms reserve
end Geo.Basin.Cold
