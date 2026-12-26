/-
SPDX-License-Identifier: MIT
每条通常行恰有 n/2 个对换。特殊行的四分之一循环移位是三层对换，
每层把第一段同另一段交换，层内 n/4 个对换，三层均为偶数。
-/
import Involutions
open ClearRows Parking
namespace OptimalSearch.Sliding.Hard
set_option maxHeartbeats 1600000
variable {n p : Nat} {r d c : Int}

theorem ordinary_even (h : Size n p) (hr : 1≤r ∧ r≤n) : Even n (line r (tau n)) := by
  have hm := h.mult
  apply even_line hr (n/2) (by omega) (by omega)
  intro c hc
  have rule := tau_spec h hc
  exact ⟨rule.1,rule.2.1,by omega,by omega⟩

def jumpQ (n : Nat) (d c : Int) :=
  if c≤(n:Int)/4 then c+d
  else if d<c ∧ c≤d+(n:Int)/4 then c-d else c

theorem jump_even (h : Size n p) (hr : 1≤r ∧ r≤n)
    (hd : (n:Int)/4 ≤ d ∧ d ≤ 3*((n:Int)/4)) :
    Even n (line r (jumpQ n d)) := by
  have hm := h.mult
  apply even_line hr (n/4) (by omega) (by omega)
  intro c hc
  unfold jumpQ
  repeat' first | split | omega

theorem jump_product (h : Size n p) (hc : 1≤c ∧ c≤n) :
    jumpQ n (3*((n:Int)/4)) (jumpQ n (2*((n:Int)/4)) (jumpQ n ((n:Int)/4) c)) =
    rho n c := by
  have hm := h.mult
  unfold jumpQ rho
  dsimp only
  repeat' first | split | omega

theorem special_even (h : Size n p) (hr : 1≤r ∧ r≤n) : Even n (line r (rho n)) := by
  have q1 := jump_even h hr (d:=(n:Int)/4) (by omega)
  have q2 := jump_even h hr (d:=2*((n:Int)/4)) (by omega)
  have q3 := jump_even h hr (d:=3*((n:Int)/4)) (by omega)
  apply ((q1.join q2).join q3).congr
  intro z hz
  by_cases e : z.1=r
  · simp [line,e,jump_product h hz.2.2]
  · simp [line,e]

def switchAt (n p : Nat) (r : Int) : Int → Int :=
  if special p r then rho n else tau n

theorem single_even (h : Size n p) (hr : 1≤r ∧ r≤n) :
    Even n (line r (switchAt n p r)) := by
  unfold switchAt
  split
  · exact special_even h hr
  · exact ordinary_even h hr

def through (n p k : Nat) (z : Pos) : Pos :=
  if z.1≤k then (z.1,switchAt n p z.1 z.2) else z

theorem through_even (h : Size n p) (k : Nat) (bound : k≤n) : Even n (through n p k) := by
  induction k with
  | zero =>
    apply (even_id n).congr
    intro z hz
    have ne : ¬z.1≤(↑(0:Nat):Int) := by have := hz.1; omega
    simp only [through,if_neg ne]; rfl
  | succ k ih =>
    apply ((ih (by omega)).join (single_even h (r:=(↑(k+1:Nat):Int)) (by omega))).congr
    intro z _
    by_cases e : z.1≤(k:Int)
    · have ne : z.1≠(↑(k+1:Nat):Int) := by omega
      have yes : z.1≤(↑(k+1:Nat):Int) := by omega
      simp only [through,if_pos e,if_pos yes,line,if_neg ne]
    by_cases ne : z.1=(↑(k+1:Nat):Int)
    · have yes : z.1≤(↑(k+1:Nat):Int) := by omega
      simp only [through,if_neg e,if_pos yes,line,if_pos ne]
      rw [ne]
    · have no : ¬z.1≤(↑(k+1:Nat):Int) := by omega
      simp only [through,if_neg e,if_neg no,line,if_neg ne]

theorem even_send (h : Size n p) : Even n (send n p) := by
  apply ((through_even h n (Nat.le_refl _)).join (even_vertical h)).congr
  intro z hz
  simp only [through,if_pos hz.2.1,verticalMap,switchAt,send]
  split <;> rfl

#print axioms jump_product
#print axioms even_send
end OptimalSearch.Sliding.Hard
