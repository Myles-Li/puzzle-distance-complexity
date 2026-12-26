-- SPDX-License-Identifier: MIT
import MDVVerifier
import MDFVectors
/-!
从全部长度 k 的上下左右串独立定义计数问题。
不使用网络、门或公式，只检查真实盘的每步与终点。
-/
namespace MDJoin.Arrow
open MDVisit ClearRows Parking Belt.Reversed DirectedTRVB MDFlow MDFlow.Bip
set_option maxHeartbeats 1500000

def alphabet : List Dir := [.up,.down,.left,.right]

theorem alphabet_ok (d : Dir) : d∈alphabet := by cases d <;> decide
theorem alphabet_fresh : Apart alphabet := by simp [alphabet,Apart]

def strings : Nat → List (List Dir)
  | 0 => [[]]
  | k+1 => gather (fun d => (strings k).map (List.cons d)) alphabet

theorem strings_length (k : Nat) : (strings k).length=4^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [strings,Nat.pow_succ]
    exact len_gather (n:=4^k) (f:=fun d => (strings k).map (List.cons d))
      alphabet (fun d => by rw [List.length_map,ih])

theorem strings_clean (k : Nat) : Apart (strings k) := by
  induction k with
  | zero => simp [strings,Apart]
  | succ k ih =>
    rw [strings]
    refine apart_gather alphabet_fresh List.head? (fun d => ?_) ?_
    · exact apart_image ih (fun _ _ eq => (List.cons.inj eq).2)
    intro d ds m
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
    rfl

theorem strings_iff (k : Nat) (ds : List Dir) : ds∈strings k ↔ ds.length=k := by
  induction k generalizing ds with
  | zero => cases ds <;> simp [strings]
  | succ k ih =>
    rw [strings,mem_gather]
    constructor
    · rintro ⟨d,_,m⟩
      obtain ⟨w,h,rfl⟩ := List.mem_map.mp m
      rw [List.length_cons,(ih w).mp h]
    intro eq
    cases ds with
    | nil => contradiction
    | cons d ds =>
      exact ⟨d,alphabet_ok d,List.mem_map.mpr ⟨ds,(ih ds).mpr (Nat.succ.inj eq),rfl⟩⟩

def census (n : Nat) (X : Normal n) (k : Nat) := ((strings k).filter (verify n X)).length

def Manhattan (n : Nat) (X : Normal n) := census n X (Geo.score n X)

theorem census_card {n : Nat} {X : Normal n} (ok : Belt.Solid n X) (k : Nat) :
    Card (fun ds => Moves n X ds (rowGoal n) ∧ ds.length=k) (census n X k) := by
  refine ⟨_,apart_keep (strings_clean k) (verify n X),?_,rfl⟩
  intro ds
  rw [List.mem_filter,strings_iff,verify_iff ok,and_comm]

#print axioms strings_clean
#print axioms strings_iff
#print axioms census_card


end MDJoin.Arrow
