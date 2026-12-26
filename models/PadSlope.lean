-- SPDX-License-Identifier: MIT
-- 从固定误差到随边长增长的误差。分数 a/b 是任意小于二的非负有理数。
import PadExact
open ClearRows Parking OptimalSearch Belt.Reversed
open OptimalSearch.Sliding.Hard (Filled)
namespace MDPad
variable {n a b t : Nat} {X : Normal n}

def width (a b n : Nat) := a*n/(2*b-a)

theorem width_bound (a b n : Nat) : n+width a b n≤(1+a)*n := by
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_left (Nat.div_le_self _ _) _

theorem width_exact (n : Nat) (small : a<2*b) :
    a*(n+width a b n)/b/2=width a b n := by
  let r := a*n%(2*b-a)
  let t := width a b n
  have e : (2*b-a)*t+r=a*n := Nat.div_add_mod _ _
  have low : r<2*b-a := Nat.mod_lt _ (by omega)
  have h : (2*b-a)*t+a*t=2*b*t := by
    rw [←Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt small)]
  have q : a*(n+t)=2*b*t+r := by
    rw [Nat.mul_add]
    omega
  rw [Nat.div_div_eq_div_mul,Nat.mul_comm b 2,q,
    Nat.mul_add_div (show 2*b>0 by omega),Nat.div_eq_of_lt (show r<2*b by omega)]
  rfl

theorem variable_threshold (f : Nat → Nat) (pick : f (n+t)/2=t)
    (ok : Filled n X) (blank : X.2=corner n) (nz : 0<Geo.score n X) :
    Within (pad t X) (f (n+t)) ↔ Walk (RealEdge n) X (Geo.score n X) (rowGoal n) := by
  have h := threshold (f (n+t)) ok blank nz
  rw [pick] at h
  exact h

theorem linear_threshold (small : a<2*b) (ok : Filled n X) (blank : X.2=corner n)
    (nz : 0<Geo.score n X) :
    let t := width a b n
    Within (pad t X) (a*(n+t)/b) ↔ Walk (RealEdge n) X (Geo.score n X) (rowGoal n) :=
  variable_threshold (fun N => a*N/b) (width_exact n small) ok blank nz

#print axioms width_bound
#print axioms width_exact
#print axioms variable_threshold
#print axioms linear_threshold
end MDPad
