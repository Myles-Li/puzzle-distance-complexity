-- SPDX-License-Identifier: MIT
-- 每个失败的矩形检验记一分，不可解另记一分。总期望上界保证至少四分之一的初始余量。
import SteerBridge
import AvgLimit
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

open Ticket.Fold.Unit
variable {n u M : Nat} {P : Nat → Board}

noncomputable def fault (n : Nat) (L : List Ticket.Watch) (X : Board) :=
  (1-accept n X)+Ticket.loss n L X

theorem quarter (e : Big n u) (r : Roster (Regular n) M P) (L : List Ticket.Watch)
    (few : 4*L.length≤2^fail u)
    (good : ∀ w∈L, Ticket.Reliable (fail u) M P (w.pass n) 1) :
    4*total M (fun i => fault n L (P i))≤3*M := by
  have loss := Ticket.Screen.expense L good
  have bound : 4*total M (fun i => Ticket.loss n L (P i)) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0<2 by decide) (n:=fail u))
    rw [Nat.mul_left_comm _ 4]
    refine Nat.le_trans (Nat.mul_le_mul_left _ loss) ?_
    rw [Nat.mul_left_comm _ M,Nat.mul_comm _ M]
    exact Nat.mul_le_mul_left _ few
  have half := half_all e.nbig r
  have a := deficit (m:=M) (R:=1) (fun i => accept n (P i))
    (by intro i _; simp only [accept];split <;> omega)
  simp only [Nat.mul_one] at a
  simp only [fault,total_add]
  omega

def Guard (e : Big n u) (g : Fixed n u) (L : List Ticket.Watch) :=
  L.length ≤ 64*u^36 ∧ ready n (fault n L) ∧
  ∀ X, fault n L X=0 → wins n X ∧ check e g X

theorem arrange (e : Big n u) (g : Fixed n u) : ∃ L, Guard e g L := by
  obtain ⟨L,len,good,pass⟩ := g.screenAll _ e.margins e.drift_high e.ext_count e.real_bound
  have t : 4≤factorE u := Nat.le_trans
    (Nat.mul_le_mul (show 2≤u by have := e.large;omega) (show 2≤u by have := e.large;omega)) e.denominator
  have few : 4*L.length≤2^fail u := Nat.le_trans (Nat.mul_le_mul t len) e.all_count
  obtain ⟨M,P,r⟩ := all_permutations n
  refine ⟨L, Nat.le_trans len e.full_count, ready_start r
    (quarter e r L few (fun w m => good _ m _ _ r)),?_⟩
  intro X eq
  unfold fault at eq
  constructor
  · simp only [accept] at eq;split at eq
    · assumption
    omega
  exact pass _ (Ticket.Screen.clear (by omega))

#print axioms quarter
#print axioms arrange
end BoardSpread.Steer

