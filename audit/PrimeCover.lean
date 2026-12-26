-- SPDX-License-Identifier: MIT
-- 公倍数下界来自对两个较小整除关系作差，无需素因数分解。
import PrimePascal
set_option maxHeartbeats 1300000
namespace SmallPrime
variable {a b m n k h T : Nat}

structure Cover (n T : Nat) : Prop where
  pos : 0<T
  all : ∀ i, 0<i → i≤n → i∣T

theorem Cover.dvd (C : Cover n T) (h : a+b+1≤n) : H a b∣T := by
  induction b generalizing a with
  | zero =>
    rw [H,Nat.add_zero,bin,Nat.mul_one]
    exact C.all _ (Nat.succ_pos _) h
  | succ b ih =>
    obtain ⟨y,u⟩ := ih (by omega : a+b+1≤n)
    obtain ⟨z,v⟩ := ih (by omega : a+1+b+1≤n)
    have p : (b+1)*H a (b+1)*y=(a+b+2)*T := by
      rw [forward,Nat.mul_assoc,←u]
    have q : (b+1)*H a (b+1)*z=(a+1)*T := by
      rw [diagonal,Nat.mul_assoc,←v]
    refine ⟨y-z,Nat.mul_left_cancel (Nat.succ_pos b) ?_⟩
    rw [←Nat.mul_assoc (b+1) (H a (b+1)),Nat.mul_sub_left_distrib,p,q,←Nat.mul_sub_right_distrib,
      show a+b+2-(a+1)=b+1 by omega]

theorem growth (h : b≤a) : 2^b≤H a b := by
  induction b with
  | zero => rw [H,Nat.add_zero,bin,Nat.mul_one];exact Nat.succ_pos _
  | succ b ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos b)
    rw [forward,Nat.pow_succ,Nat.mul_comm (2^b) 2,←Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

theorem Cover.lower (C : Cover n T) (h : a+a+1≤n) : 2^a≤T :=
  Nat.le_trans (growth (Nat.le_refl a)) (Nat.le_of_dvd C.pos (C.dvd h))

theorem Cover.pascal (C : Cover m T) (large : m<h)
    (start : h≤n) (step : k≤m) (lt : n<h+k) : h∣T*bin n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      by_cases stop : h=n+1
      · subst h
        obtain ⟨u,e⟩ := C.all _ (Nat.succ_pos k) step
        rw [e,Nat.mul_right_comm,edge,Nat.mul_assoc]
        exact Nat.dvd_mul_right _ _
      rw [bin,Nat.mul_add]
      exact Nat.dvd_add (ih (by omega) step (by omega)) (ih (by omega) (by omega) (by omega))

theorem Cover.more (C : Cover m T) : Cover (m+m) (T*bin (m+m) m) := by
  refine ⟨Nat.mul_pos C.pos (SmallPrime.pos (by omega)),?_⟩
  intro h p q
  by_cases little : h≤m
  · exact Nat.dvd_trans (C.all _ p little) (Nat.dvd_mul_right _ _)
  exact C.pascal (by omega) q (Nat.le_refl m) (by omega)

theorem dyadic (k : Nat) : ∃ T, Cover (2^k) T ∧ T≤2^(2*2^k) := by
  induction k with
  | zero =>
    refine ⟨1,⟨by decide,?_⟩,by decide⟩
    intro i p q
    rw [Nat.pow_zero] at q
    rw [show i=1 by omega]
    exact Nat.dvd_refl _
  | succ k ih =>
    obtain ⟨T,c,h⟩ := ih
    rw [Nat.pow_succ,Nat.mul_two]
    refine ⟨_,c.more,?_⟩
    have p := Nat.mul_le_mul h (upper (2^k+2^k) (2^k))
    rw [←Nat.pow_add,show 2*2^k+(2^k+2^k)=2*(2^k+2^k) by omega] at p
    exact p

end SmallPrime
#print axioms SmallPrime.Cover.lower
#print axioms SmallPrime.dyadic
