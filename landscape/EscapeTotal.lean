/-
SPDX-License-Identifier: MIT
先证任意已完成前缀均可延长到目标，再给出含跨轮重复的总展开数上界。
对共同起点导出的标记极小盘，单看首轮互异的盘面已达单指数下界。
-/
import EscapeClimb
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Exit
open Geo.Basin.Breadth
namespace Geo.Basin.EHC
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

variable {C : Log n} {early : Bool} {steps cost rounds : Nat}

theorem power (n : Nat) : n<2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem total_bound (size : 5≤n) (ok : Solvable n x) :
    score n x*4^(67596*n+1)≤2^(135196*n) := by
  have low : score n x≤(n*n-1)*(2*n) :=
    Nat.le_of_lt_succ (Front.small (goal_full (by omega)) ok.1)
  have le := Nat.le_of_lt (power n)
  have square := Nat.le_trans (Nat.sub_le (n*n) 1) (Nat.mul_le_mul le le)
  have dims := Nat.mul_le_mul_left 2 le
  have price := Nat.le_trans low (Nat.mul_le_mul square dims)
  rw [←Nat.pow_add,show 2*2^n=2^(n+1) by rw [Nat.pow_succ,Nat.mul_comm],←Nat.pow_add] at price
  apply Nat.le_trans (Nat.mul_le_mul_right _ price)
  rw [show 4^(67596*n+1)=2^(2*(67596*n+1)) by rw [Nat.pow_mul 2 2 (67596*n+1)],
      ←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Climb.finish (p : Climb early x y steps cost rounds) (size : 5≤n) (ok : Solvable n x) :
    ∃ l u v, Climb early y (rowGoal n) l u v ∧
      Climb early x (rowGoal n) (steps+l) (cost+u) (rounds+v) := by
  obtain ⟨l,u,v,q⟩ := solve early size (p.result size ok).2.1
  exact ⟨l,u,v,q,p.join q⟩

theorem Climb.upper (p : Climb early x y steps cost rounds) (size : 5≤n) (ok : Solvable n x) :
    rounds≤score n x ∧ steps≤score n x*(67596*n) ∧
    cost≤score n x*4^(67596*n+1) ∧ cost≤2^(135196*n) := by
  obtain ⟨_,_,count,small,price⟩ := p.result size ok
  have le : rounds≤score n x := by omega
  have h := Nat.le_trans price (Nat.mul_le_mul_right _ le)
  exact ⟨le,Nat.le_trans small (Nat.mul_le_mul_right _ le),h,Nat.le_trans h (total_bound size ok)⟩

theorem Climb.lower {R h : Nat} (p : Climb early x y steps cost rounds)
    (size : 5≤n) (high : n≤2*R) (a : Trap n R h s x) (goal : y=rowGoal n) :
    2^(n-1)≤cost ∧ ∃ y k C, Phase early x y k C ∧ Distinct (boards C) ∧
      2^(n-1)≤C.length ∧ C.length≤cost := by
  cases p with
  | stay => exact False.elim (a.unsolved goal)
  | push p _ =>
    obtain ⟨clean,many⟩ := p.witness size high a
    exact ⟨by omega,_,_,_,p,clean,many,by omega⟩

def Cost (early : Bool) (x : Normal n) (lo : Nat) :=
  (∃ steps cost rounds, Climb early x (rowGoal n) steps cost rounds) ∧
  (∀ y k u v, Climb early x y k u v → u≤2^(135196*n)) ∧
  (∀ k u v, Climb early x (rowGoal n) k u v →
    Walk (RealEdge n) x k (rowGoal n) ∧ v=score n x ∧
      k≤score n x*(67596*n) ∧ lo≤u ∧ u≤score n x*4^(67596*n+1))

theorem hard {R h : Nat} (size : 5≤n) (high : n≤2*R)
    (a : Trap n R h s x) (early : Bool) : Cost early x (2^(n-1)) := by
  refine ⟨solve early size a.solvable,fun _ _ _ _ p => (p.upper size a.solvable).2.2.2,?_⟩
  intro k u v p
  obtain ⟨path,_,count,_⟩ := p.result size a.solvable
  obtain ⟨_,short,price,_⟩ := p.upper size a.solvable
  rw [zero_score] at count
  exact ⟨path,by omega,short,(p.lower size high a rfl).1,price⟩

#print axioms Climb.finish
#print axioms Climb.upper
#print axioms Climb.lower
#print axioms hard
end Geo.Basin.EHC
