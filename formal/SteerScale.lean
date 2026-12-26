-- SPDX-License-Identifier: MIT
-- 用整数刻度同时控制转移成本和异常比例。对数因子也进入指数。
import SteerRoute
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

open Ticket.Fold.Unit
variable {n u i : Nat}

def weight (u : Nat) := logWidth (u+1)^5
def step (u : Nat) := (u+1)^12/weight u+1
def power (u : Nat) := (u+1)^16*weight u^2

theorem dimensions (hi : n<(u+1)^20) :
    n*n ≤ power u*step u^2 ∧
    step u*(3*power u) ≤ 3*(2*((u+1)^28*weight u)) := by
  let y := u+1
  have pos : 0<y := Nat.zero_lt_succ _
  have vp : 0<weight u := Nat.pow_pos (Nat.zero_lt_succ _)
  have vs : weight u≤y^12 := Nat.le_trans (Nat.pow_le_pow_left (log_small pos) 5)
    (Nat.pow_le_pow_right pos (by decide))
  have e := Nat.mod_add_div (y^12) (weight u)
  have m := Nat.mod_lt (y^12) vp
  have a : weight u*step u=weight u*(y^12/weight u)+weight u := Nat.mul_succ _ _
  have lo : y^12≤weight u*step u := by omega
  have up : weight u*step u≤2*y^12 := by omega
  constructor
  · have x : n*n≤y^16*(y^12)^2 := by
      rw [←Nat.pow_mul,←Nat.pow_add,show 16+12*2=20+20 by decide,Nat.pow_add]
      exact Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.le_of_lt hi)
    rw [power,Nat.mul_assoc,←Nat.mul_pow]
    exact Nat.le_trans x (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 2))
  have j := Nat.mul_le_mul_left (3*(y^16*weight u)) up
  rw [show 28=16+12 by decide,Nat.pow_add]
  simpa only [y,power,Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using j

theorem few_changes (hi : n<(u+1)^20) (small : i<step u*(3*power u)) :
    spare n (2*i) ≤ 264000*n*((u+1)^28*weight u) := by
  let x := (u+1)^28*weight u
  have p : 0<x := Nat.mul_pos (Nat.pow_pos (Nat.zero_lt_succ _))
    (Nat.pow_pos (Nat.zero_lt_succ _))
  have shape : 2*i≤3*(4*x) := by
    have h : i≤3*(2*x) := Nat.le_trans (Nat.le_of_lt small) (dimensions hi).2
    omega
  have b : spare n (2*i)≤spare n (3*(4*x)) := by
    unfold spare
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ shape) _))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ shape))
  refine Nat.le_trans b (Nat.le_trans (spare_le n (4*x) (Nat.mul_pos (by decide) p)) (Nat.le_of_eq ?_))
  rw [Nat.mul_left_comm (66000*n) 4,←Nat.mul_assoc 4 (66000*n),←Nat.mul_assoc 4 66000]

theorem room_for_moves (e : Big n u) (small : i<step u*(3*power u)) :
    allowance n u+spare n (2*i) ≤ Ticket.Fold.Unit.upper n u := by
  have p : 0<u := by have := e.large;omega
  have low := Nat.le_trans (Nat.pow_le_pow_right p (show 1≤20 by decide)) e.lo
  rw [Nat.pow_one] at low
  have wd : logWidth (u+1)≤height n+1 := by
    have x : n<2^(n.log2+1) := Nat.lt_log2_self
    have lt : u+1<2^(n.log2+2) := by
      rw [show n.log2+2=(n.log2+1)+1 by omega,Nat.pow_succ];omega
    have k : logWidth (u+1)≤n.log2+2 := (Nat.log2_lt (Nat.succ_ne_zero u)).mpr lt
    unfold height;omega
  have bound := Nat.mul_le_mul (Nat.mul_le_mul_left 264000 e.upper)
    (Nat.mul_le_mul (Nat.pow_le_pow_left (show u+1≤2*u by omega) 28) (Nat.pow_le_pow_left wd 5))
  have h : spare n (2*i)≤(264000*2*2^28)*(u^48*(height n+1)^5) := by
    refine Nat.le_trans (few_changes e.hi small) (Nat.le_trans bound (Nat.le_of_eq ?_))
    rw [Nat.mul_pow,show 48=20+28 by decide,Nat.pow_add];ac_rfl
  unfold allowance Ticket.Fold.Unit.upper
  omega
theorem power_bound (hi : n<(u+1)^20) (l : n.log2+1≤20*logWidth (u+1)) :
    n^4*(n.log2+1)^50 ≤ 20^50*power u^5 := by
  rw [power,weight,←Nat.pow_mul (logWidth _),show 5*2=10 by decide]
  refine Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_lt hi) 4)
    (Nat.pow_le_pow_left l 50)) (Nat.le_of_eq ?_)
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
      show 20*4=80 by decide,show 10*5=50 by decide]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]


#print axioms dimensions
#print axioms few_changes
#print axioms room_for_moves
#print axioms power_bound
end BoardSpread.Steer

