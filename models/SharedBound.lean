-- SPDX-License-Identifier: MIT
-- 从可归位性出发，接入全部真实步、可达性传递与小支撑归位。
import models.CarrySort
import SlideFinish
namespace Freight
open SlideCore SharedLine SharedGrid

variable {n k N P C : Nat} {A : Board} {a : Cell}

def Solvable (n : Nat) (A : Board) (a : Cell) := ∃ m, Run n A id a (n-1,n-1) m

theorem repair_cost (s : Scale n k) (loss : n*n-N ≤ 58*(n*k)) :
    12000*n*(n*n-N+1) ≤ 708000*(n*n*k) := by
  have nk := s.nk
  have nn := s.npos
  have b := Nat.mul_le_mul_left n (show n*n-N+1≤59*(n*k) by omega)
  rw [Nat.mul_left_comm n 59,← Nat.mul_assoc n n k] at b
  rw [Nat.mul_assoc 12000]
  omega

theorem freight_bound (deliver : Delivery C) (place : Placement P) (s : Scale n k)
    (sol : Solvable n A a) :
    Run n A id a (n-1,n-1) (md n A a + (transit C P+708008)*(n*n*k)) := by
  obtain ⟨m,z⟩ := sol
  have a0 := of_sol z
  obtain ⟨B,r,cap⟩ := normal a0 z.src ((corner_core s.lo).valid s.fit)
  obtain ⟨D,d,M,H,v,loss,sep,hit⟩ := freight deliver place s (a0.moves r)
  have big := Nat.le_trans s.lo s.size
  have tail := sparse_finish (by omega : 5≤n) ⟨_,(r.trans v).reverse.trans z⟩ H hit sep
  apply ((r.trans v).trans tail).weaken
  have pay := repair_cost s loss
  have rt := s.rate
  rw [Nat.add_mul]
  omega

def Root (n k : Nat) : Prop := k*k ≤ n ∧ n < (k+1)*(k+1)

theorem root_exists (n : Nat) : ∃ k, Root n k := by
  have witness : ∃ r : Nat, n < (r+1)*(r+1) :=
    ⟨n,Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_left _ (by omega))⟩
  obtain ⟨k,high,minimal⟩ := minimum id witness
  refine ⟨k,?_,high⟩
  cases k with
  | zero => simp
  | succ k =>
    by_cases e : n < (k+1)*(k+1)
    · exact False.elim (Nat.not_succ_le_self k (minimal k e))
    omega

def factor (C P : Nat) := transit C P + 2028000

theorem all_bound (deliver : Delivery C) (place : Placement P) (big : 5≤n)
    (root : Root n k) (sol : Solvable n A a) :
    Run n A id a (n-1,n-1) (md n A a + factor C P*(n*n*k)) := by
  by_cases e : 13≤k
  · apply (freight_bound deliver place ⟨e,root.1,root.2⟩ sol).weaken
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by unfold factor; omega)) _
  have small := Nat.mul_le_mul (by omega : k+1≤13) (by omega : k+1≤13)
  have cap := root.2
  have kp : 1≤k := by
    by_cases z : k=0
    · subst k; simp at cap; omega
    omega
  have rough := sparse_finish big sol (N:=0) (fun _ => a)
    (by intro i hi; omega) (by intro i j hi; omega)
  apply rough.weaken
  have row := Nat.mul_le_mul_left n (show n≤168 by omega)
  rw [Nat.mul_comm n 168] at row
  have mul := Nat.mul_le_mul_left n (show n*n-0+1 ≤ 169*n by omega)
  rw [Nat.mul_left_comm n 169] at mul
  have adjust := Nat.le_mul_of_pos_right (n*n) kp
  rw [Nat.mul_assoc 12000,factor,Nat.add_mul]
  exact Nat.le_trans (show 12000*(n*(n*n-0+1)) ≤ 2028000*(n*n*k) from by omega)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))

-- 可直接从 k 的存在性引理消去外部根号参数。只剩同一个置换原语。
theorem delivered_bound (place : Placement P) (big : 5≤n) (sol : Solvable n A a) :
    ∃ k, Root n k ∧ Run n A id a (n-1,n-1) (md n A a + factor 500000 P*(n*n*k)) := by
  obtain ⟨k,h⟩ := root_exists n
  exact ⟨k,h,all_bound delivery place big h sol⟩

#print axioms freight_bound
#print axioms delivered_bound
end Freight


