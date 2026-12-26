-- SPDX-License-Identifier: MIT
-- 最大余量只用本地已证明的 K n^(5/2)。对比该尺度多一个固定正幂的承诺，
-- 可在大尺寸用三次函数取代真实距离，并推出单个中央门限投影的二次长度下界。
import SqActual
import CutGap
set_option maxHeartbeats 1500000
namespace LiteralLength
open SizeGate (slider)
open SquareProjection (actual_radius)

noncomputable def standard (x : Int) := (slider x.natAbs : Int)

private theorem cubecast {x : Int} (h : 0≤x) :
    ((x.natAbs^3 : Nat) : Int) = x^3 := by
  rw [show 3=2+1 by decide,Nat.pow_succ,Nat.pow_two,Int.ofNat_mul,Int.ofNat_mul,
      Int.natAbs_of_nonneg h,Int.pow_succ,Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]

theorem diffsq {x : Int} (h : 0≤x) (large : 5≤x.natAbs) :
    (standard x-x^3).natAbs^2≤2^88*x.natAbs^5 := by
  rw [standard,←cubecast h]
  obtain ⟨lo,hi⟩ := actual_radius _ large
  by_cases d : x.natAbs^3≤slider x.natAbs
  · have e : ((slider x.natAbs : Int)-↑(x.natAbs^3 : Nat)).natAbs =
        slider x.natAbs-x.natAbs^3 := by omega
    rw [e]
    exact Nat.le_trans hi (Nat.mul_le_mul_right _ (by decide))
  have e : ((slider x.natAbs : Int)-↑(x.natAbs^3 : Nat)).natAbs ≤ 5*x.natAbs := by omega
  have q := Nat.pow_le_pow_left e 2
  rw [Nat.mul_pow] at q
  exact Nat.le_trans q (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (by omega) (by decide)))

theorem true_gap {r n z v : Nat} (large : 2^(88*r)<n) (err : z^2≤2^88*n^5)
    (gap : n^(5*r+1)≤v^(2*r)) : z<v := by
  apply Nat.lt_of_not_ge
  intro wrong
  have p := Nat.pow_le_pow_left (Nat.le_trans (Nat.pow_le_pow_left wrong 2) err) r
  rw [←Nat.pow_mul,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at p
  have lt := Nat.mul_lt_mul_of_pos_right large (Nat.pow_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) large) (n:=5*r))
  rw [Nat.mul_comm n,←Nat.pow_succ] at lt
  exact Nat.not_le_of_gt lt (Nat.le_trans gap p)

def Wide (A B : Digits) (m r : Nat) :=
  ∀ k w, Group 0 m k w →
    (A.out w).natAbs^(5*r+1) ≤ (standard (A.out w)-B.out w).natAbs^(2*r)

theorem standard_length {A B : Digits} {neg : Bool} {m t r : Nat}
    (p : Computes A B standard neg m t) (canonical : Canonical A m)
    (gap : Wide A B m r) (pos : 1≤r) (large : 88*r+4≤m)
    (left : 2*t≤m) (right : m≤2*t+2) :
    m*m≤1024*(A.len+B.len) := by
  have s := p.width (by omega) (by omega)
  apply cubic_length p (by omega) left right
  intro k w ok
  obtain ⟨lead,_⟩ := canonical k w ok
  have step : 2^(88*r)<(A.out w).natAbs := by
    have h := Nat.pow_le_pow_right (show 0<2 by decide)
      (show 88*r+1≤A.len-1 by omega)
    rw [Nat.pow_succ] at h
    have : 0<2^(88*r) := Nat.pow_pos (by decide)
    omega
  have big : 5≤(A.out w).natAbs := by
    have := Nat.pow_le_pow_right (show 0<2 by decide) (show 3≤88*r by omega)
    omega
  exact true_gap step (diffsq (A.nonnegative w) big) (gap _ _ ok)

end LiteralLength
#print axioms LiteralLength.standard_length
#print axioms LiteralLength.true_gap
