-- SPDX-License-Identifier: MIT
-- 令 L 为二进制规模。取偶数个独立换位，每组有足够多的候选横边。
import BasinBottom
namespace Geo.Basin.Heat
set_option maxHeartbeats 1200000

def groups (n L : Nat) := 2*((n*L)/2^35)
def options (n L : Nat) := (2^28*n)/L+1

structure Bounds (n L r s : Nat) : Prop where
  big : 5≤n
  even : r%2=0
  positive : 0<r
  base : 0<s
  low : n*L≤r*2^36
  high : r*2^34≤n*L
  enough : 2^28*n≤s*L
  limit : s*L≤2^29*n
  room : r*s≤n/2*(n/2)

variable {n L r s : Nat}

theorem packed (big : 5≤n) (pos : 0<L)
    (high : r*2^34≤n*L) (lim : s*L≤2^29*n) : 32*(r*s)≤n*n ∧ r*s≤n/2*(n/2) := by
  have a : 32*(r*s)≤n*n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0<2^29 by decide) pos)
    calc
      2^29*L*(32*(r*s))=(r*2^34)*(s*L) := by
        rw [show 2^34=2^29*32 by decide]
        ac_rfl
      _ ≤ (n*L)*(2^29*n) := Nat.mul_le_mul high lim
      _ = 2^29*L*(n*n) := by ac_rfl
  have c : n≤3*(n/2) := by omega
  have m := Nat.mul_le_mul c c
  rw [Nat.mul_mul_mul_comm] at m
  have z := Nat.zero_le ((n/2)*(n/2))
  exact ⟨a,by omega⟩

theorem bounds (large : 128≤L) (lower : 2^L≤n) :
    Bounds n L (groups n L) (options n L) := by
  have p : 0<L := by omega
  have nl : L≤n := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    (Cold.fit large lower)
  have big : 5≤n := by omega
  have tall : 2^35≤n := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) lower
  have total : 2^35≤n*L := Nat.le_trans tall (Nat.le_mul_of_pos_right _ p)
  have top : 2^28*n<options n L*L :=
    (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)
  have lim : options n L*L≤2^29*n := by
    have c := Nat.div_mul_le_self (2^28*n) L
    rw [options,Nat.succ_mul]
    omega
  have high : groups n L*2^34≤n*L := by
    rw [groups,Nat.mul_comm 2 (_ / _),Nat.mul_assoc,show 2*2^34=2^35 by decide]
    -- 合并为除式乘以除数。
    exact Nat.div_mul_le_self _ _
  refine ⟨big,?_,?_,Nat.succ_pos _,?_,high,Nat.le_of_lt top,lim,(packed big p high lim).2⟩
  all_goals unfold groups; omega

#print axioms bounds
end Geo.Basin.Heat
