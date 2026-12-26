-- SPDX-License-Identifier: MIT
-- 展开优先次序网络的费用，控制两种成盘方式中固定记录项的总和。
import MDFShortGrid
namespace MDBudget.Priority
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

theorem expanded (d r : Nat) :
    cap d r=6330*(d*d)+6290*(d*r)+1408*(r*r)+5905*d+3279*r+1974 := by
  have h (k a : Nat) : d*(k*a)=k*(d*a) := Nat.mul_left_comm _ _ _
  have j (k a : Nat) : r*(k*a)=k*(r*a) := Nat.mul_left_comm _ _ _
  simp only [cap,Plain.cap,assembleCost,replayCost,overhead,modeCost,
    Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one,Nat.one_mul,h,j,Nat.mul_comm r d]
  omega

theorem quadratic (d r : Nat) : cap d r≤6330*((d+r+1)*(d+r+1)) := by
  simp only [expanded,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_comm r d]
  have u := Nat.zero_le (d*r)
  have v := Nat.zero_le (r*r)
  omega

#print axioms expanded
#print axioms quadratic
end MDBudget.Priority

namespace MDBudget.PriorityBoard
set_option maxHeartbeats 900000
set_option maxRecDepth 6500

def ceiling (n : Nat) := 905*((n*n+1)*(n*n+1))+3*(n*n)

theorem spareCost (d r z : Nat) (h : z≤100*(d+r+1)) :
    Priority.cap d r+z≤size d r*size d r := by
  have a : 100*(d+r+1)≤size d r := by unfold size;omega
  have b := Nat.mul_le_mul a a
  rw [MDGrid.four_mul] at b
  have c := Priority.quadratic d r
  have u : d+r+1≤(d+r+1)*(d+r+1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem price (d r z : Nat) (h : z+3≤100*(d+r+1)) :
    cost d r+gridCost (size d r)+z≤ceiling (size d r) := by
  have h := spareCost d r (z+3) h
  unfold cost gridCost ceiling Switches.extra
  omega

theorem extended (d r z : Nat) (h : z+Extra.cap d r+4≤100*((d+r+1)+(d+4*r)+1)) :
    extendedCost d r+gridCost (size (d+r+1) (d+4*r))+z≤ceiling (size (d+r+1) (d+4*r)) := by
  have t := price (d+r+1) (d+4*r) (z+Extra.cap d r+1) (by omega)
  unfold extendedCost
  omega

theorem charge_bound (b : Bool) (v q : Nat) :
    charge b v q≤ceiling (scaleSide b v q) := by
  unfold charge cap
  cases b
  · have e : scaleSide false v q=size (v+q) (3*q+1) := by
      simp only [scaleSide,size,Bool.false_eq_true,if_false]
      omega
    rw [e]
    have u := price (v+q) (3*q+1) (FromCircuit.cap v q+2) (by unfold FromCircuit.cap;omega)
    simp only [Bool.false_eq_true,if_false]
    omega
  have e : scaleSide true v q=size ((v+q)+(3*q+1)+1) ((v+q)+4*(3*q+1)) := by
    simp only [scaleSide,size,if_true]
    omega
  rw [e]
  have u := extended (v+q) (3*q+1) (FromCircuit.cap v q+2)
    (by unfold FromCircuit.cap Extra.cap;omega)
  simp only [if_true]
  omega

#print axioms charge_bound
end MDBudget.PriorityBoard

namespace MDBudget.FromShort
open MDBudget.PriorityBoard

theorem bill_bound (b : Bool) (v r : Nat) : bill b v r≤ceiling (span b v r) := by
  unfold bill
  cases b
  · have e : span false v r=size (v+1) (r+1) := by
      simp only [span,size,Bool.false_eq_true,if_false]
      omega
    rw [e]
    have u := price (v+1) (r+1) (cost v r+2) (by unfold cost;omega)
    simp only [Bool.false_eq_true,if_false]
    omega
  have e : span true v r=size ((v+1)+(r+1)+1) ((v+1)+4*(r+1)) := by
    simp only [span,size,if_true]
    omega
  rw [e]
  have u := extended (v+1) (r+1) (cost v r+2) (by unfold cost Extra.cap;omega)
  simp only [if_true]
  omega

#print axioms bill_bound
end MDBudget.FromShort
