-- SPDX-License-Identifier: MIT
import BeltSearch
open OptimalSearch OptimalSearch.Sliding.Hard
namespace Belt

/-!
不调用实分析，把“对显式输入位数指数大”写作整数幂的比较。
w 是每格用于表示 n² 种符号的位数，允许恰好多给一位。
-/

theorem fact_segment (a m : Nat) : a^m ≤ fact (a+m) := by
  induction m with
  | zero =>
    rw [Nat.pow_zero,Nat.add_zero]
    exact fact_pos a
  | succ m ih =>
    rw [Nat.pow_succ,Nat.add_succ,fact,Nat.mul_comm (a+m+1)]
    exact Nat.mul_le_mul ih (by omega)

theorem increasing (a b : Nat) : fact a ≤ fact (a+b) := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih =>
    rw [Nat.add_succ,fact]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (by omega))

theorem half (q : Nat) : (q/2)^(q/2) ≤ fact q := by
  have h := increasing (q/2+q/2) (q-(q/2+q/2))
  rw [show q/2+q/2+(q-(q/2+q/2)) = q by omega] at h
  exact Nat.le_trans (fact_segment _ _) h

theorem short_word {n w u : Nat} (wide : 2^w ≤ 2*(n*n)) (big : 256 ≤ u)
    (close : n ≤ 256*u) : 2^w ≤ u^5 := by
  have b : n ≤ u^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    exact Nat.le_trans close (Nat.mul_le_mul_right _ big)
  have q := Nat.mul_le_mul b b
  rw [← Nat.pow_add] at q
  exact Nat.le_trans wide (by
    rw [Nat.mul_comm 2,Nat.pow_succ u 4]
    exact Nat.mul_le_mul q (by omega))

theorem area {n u p : Nat} (up : n ≤ 256*u) (vp : n ≤ 8192*p) :
    n*n ≤ (256*8192)*(u*p) := by
  have z := Nat.mul_le_mul up vp
  rw [Nat.mul_assoc 256,Nat.mul_left_comm u,← Nat.mul_assoc] at z
  exact z

theorem exponential {n w : Nat} (big : 65536 ≤ n) (wide : 2^w ≤ 2*(n*n)) :
    2^(w*(n*n)) ≤ (countBound n (n/4096))^(5*(256*8192)) := by
  let u := n/64/2
  let p := n/4096
  let c := 256*8192
  have a : n ≤ 256*u := by omega
  have b : n ≤ 8192*p := by omega
  have word := short_word wide (by omega) a
  have d : n*n ≤ c*(u*p) := area a b
  calc
    2^(w*(n*n)) = (2^w)^(n*n) := Nat.pow_mul _ _ _
    _ ≤ (u^5)^(n*n) := Nat.pow_le_pow_left word _
    _ = u^(5*(n*n)) := (Nat.pow_mul _ _ _).symm
    _ ≤ u^(5*(c*(u*p))) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 5 d)
    _ = ((u^u)^p)^(5*c) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (5*c),Nat.pow_mul u (u*p),Nat.pow_mul u u p]
    _ ≤ (fact (n/64)^p)^(5*c) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (half _) p) _

#print axioms exponential
end Belt

