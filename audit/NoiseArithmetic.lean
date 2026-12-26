-- SPDX-License-Identifier: MIT
-- 预算位于整数区间内部，向上或向下一个单位均安全。
import NoiseWord
set_option maxHeartbeats 1300000
namespace CubicNoise

theorem expand (n x : Nat) :
    (n+x)^3=n^3+3*n^2*x + 3*(n*(x*x)) + x^3 := by
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul]
  have trip (a : Nat) : 3*a=a+a+a := by omega
  rw [trip,trip,Nat.add_mul,Nat.add_mul]
  simp only [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]
  omega

theorem square (m : Nat) (x : Stream) :
    16*(payload m x*payload m x)≤N m := by
  have t := Nat.le_of_lt (bounded m x)
  rw [shape,Nat.mul_left_comm (4^m) 16]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul t t)

theorem tail (m : Nat) (x : Stream) :
    4*(3*(N m*(payload m x*payload m x))+(payload m x)^3)≤(N m)^2 := by
  have e := Nat.mul_le_mul_left (N m) (square m x)
  rw [Nat.mul_left_comm (N m) 16] at e
  have a := Nat.mul_le_mul_right (payload m x*payload m x) (Nat.le_of_lt (below m x))
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]
  omega

theorem interior (m : Nat) (x : Stream) :
    (side m x)^3+1≤budget m x ∧ budget m x+1≤(side m x)^3+(side m x)^2 := by
  have g := mid m
  have lo := Nat.pow_le_pow_left (large m) 2
  have hi := Nat.pow_le_pow_left (show N m≤side m x from Nat.le_add_right _ _) 2
  have rem := tail m x
  have e : (side m x)^3=(N m)^3+3*(N m)^2*payload m x+
      3*(N m*(payload m x*payload m x))+(payload m x)^3 := expand _ _
  have u := Nat.zero_le (N m*(payload m x*payload m x))
  unfold budget
  omega

theorem jump (n : Nat) : n^3+n^2<(n+1)^3 := by
  rw [expand,Nat.mul_one,Nat.mul_one]
  have := Nat.zero_le (n^2)
  omega

end CubicNoise
#print axioms CubicNoise.interior
#print axioms CubicNoise.jump
