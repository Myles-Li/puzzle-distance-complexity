-- SPDX-License-Identifier: MIT
-- 若一个长区间中没有新的素数，已有公倍数的七次幂会成为过长区间的公倍数。
import PrimeCover
set_option maxHeartbeats 1400000
namespace SmallPrime
variable {n m a b c k p T : Nat}

def Prime (p : Nat) := 1<p ∧ ∀ a b, p=a*b → a=1 ∨ b=1

def Far (m : Nat) := ∃ p, m<p ∧ p≤64*m ∧ Prime p

theorem split (_large : 64≤m) (none : ¬Far m) (lo : m<n) (hi : n≤64*m) :
    ∃ a b, 2≤a ∧ 2≤b ∧ n=a*b := by
  apply Classical.byContradiction
  intro h
  refine none ⟨n,lo,hi,by omega,?_⟩
  intro a b eq
  by_cases az : a=0
  · rw [az,Nat.zero_mul] at eq;omega
  by_cases bz : b=0
  · rw [bz,Nat.mul_zero] at eq;omega
  by_cases aa : a=1
  · exact .inl aa
  by_cases bb : b=1
  · exact .inr bb
  exact False.elim (h ⟨a,b,by omega,by omega,eq⟩)

theorem shrink (large : 64≤m) (none : ¬Far m) (lo : m<n)
    (hi : n≤2^(k+1)*m) (short : k+1≤6) :
    ∃ a b, 0<a ∧ a≤m ∧ 0<b ∧ b≤2^k*m ∧ n=a*b := by
  have small := Nat.pow_le_pow_right (show 0<2 by decide) short
  have up := Nat.le_trans hi (Nat.mul_le_mul_right m (show 2^(k+1)≤64 from small))
  obtain ⟨a,b,pa,pb,eq⟩ := split large none lo up
  rw [Nat.pow_succ,Nat.mul_right_comm,Nat.mul_comm _ 2] at hi
  have aa := Nat.mul_le_mul_right b pa
  have bb := Nat.mul_le_mul_left a pb
  by_cases little : a≤m
  · exact ⟨a,b,by omega,little,by omega,by omega,eq⟩
  have v := Nat.mul_le_mul_right b (by omega : 64≤a)
  exact ⟨b,a,by omega,by omega,by omega,by omega,by rw [Nat.mul_comm];exact eq⟩

theorem grow (large : 64≤m) (none : ¬Far m) (C : Cover m T)
    (short : k≤6) (pos : 0<n) (hi : n≤2^k*m) : n∣T^(k+1) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at hi
    rw [Nat.pow_one]
    exact C.all n pos hi
  | succ k ih =>
    by_cases small : n≤m
    · have a := C.all n pos small
      rw [Nat.pow_succ]
      exact Nat.dvd_trans a (Nat.dvd_mul_left _ _)
    obtain ⟨a,b,pa,ca,pb,cb,eq⟩ := shrink large none (by omega) hi short
    rw [eq,Nat.pow_succ,Nat.mul_comm a]
    exact Nat.mul_dvd_mul (ih (by omega) pb cb) (C.all _ pa ca)

theorem contradiction (large : 64≤m) (C : Cover m T) (bound : T≤2^(2*m)) : Far m := by
  apply Classical.byContradiction
  intro none
  have newCover : Cover (64*m) (T^7) :=
    ⟨Nat.pow_pos C.pos,fun _ pos hi => grow (k:=6) large none C (by decide) pos hi⟩
  have lo := newCover.lower (by omega : 16*m+16*m+1≤64*m)
  have hi := Nat.pow_le_pow_left bound 7
  rw [←Nat.pow_mul] at hi
  have small := Nat.pow_le_pow_right (show 0<2 by decide)
    (show (2*m)*7+1≤16*m by omega)
  rw [Nat.pow_succ] at small
  have pos := Nat.pow_pos (show 0<2 by decide) (n:=(2*m)*7)
  omega

theorem exists_prime (m : Nat) :
    ∃ p, m<p ∧ 64<p ∧ p≤128*(m+64) ∧ Prime p := by
  let k := (m+64).log2+1
  have high : m+64<2^k := Nat.lt_log2_self
  have low : 2^k≤2*(m+64) := by
    have le := (Nat.le_log2 (show m+64≠0 by omega)).mp (Nat.le_refl _)
    dsimp only [k]
    rw [Nat.pow_succ]
    omega
  obtain ⟨T,C,h⟩ := dyadic k
  obtain ⟨p,a,b,prim⟩ := contradiction (by omega) C h
  exact ⟨p,by omega,by omega,by omega,prim⟩

end SmallPrime
#print axioms SmallPrime.exists_prime
