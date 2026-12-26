-- SPDX-License-Identifier: MIT
-- 最短距离、曼哈顿和与二者差值都满足格差稳定性，常数与真实位置无关。
import AvgExtend
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

open SlideCore.Finishing
variable {n : Nat} {A C : Board} {L : List Cell}

noncomputable def excess (n : Nat) (A : Board) := opt n A-rawMD n A

theorem diff.symm (h : diff L A C) : diff L C A := fun _ e => h _ (Ne.symm e)
theorem diff.nil (h : diff [] A C) : A=C := by
  funext x
  exact Classical.byContradiction (fun e => by have := h _ e;simp at this)

theorem bill_le (n l : Nat) (pos : 0<l) :
    rate n*(l+5)+2*n*l ≤ unit n*((l+1)/2) := by
  let x := (l+1)/2
  have a := Nat.mul_le_mul_left n (show 1≤x by dsimp only [x];omega)
  have b := Nat.mul_le_mul_left n (show l≤2*x by dsimp only [x];omega)
  rw [Nat.mul_left_comm] at b
  rw [Nat.mul_one] at a
  change _ ≤ unit n*x
  simp only [rate,unit,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  rw [Nat.mul_comm n 5]
  omega

theorem opt_step (hn : 5≤n) (a : wins n A) (c : Regular n C) (w : wins n C)
    (h : diff L A C) : opt n A≤opt n C+rate n*(L.length+5) := by
  obtain ⟨p,_,x⟩ := a
  obtain ⟨q,y⟩ := opt_spec w
  rw [Nat.add_comm]
  exact opt_le ((jump_span hn (x.trans y.1.reverse) c h).trans y.1)

theorem opt_stable (hn : 5≤n) : stable n (opt n) := by
  intro A C _ a c w L h
  cases L with
  | nil => rw [h.nil];exact Nat.le_add_right _ _
  | cons x L =>
    have b := bill_le n (x::L).length (by simp)
    have g := opt_step hn a c w h
    exact Nat.le_trans g (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) b) _)

theorem md_stable (n : Nat) : stable n (rawMD n) := by
  intro A C a _ _ _ L h
  cases L with
  | nil => rw [h.nil];exact Nat.le_add_right _ _
  | cons x L =>
    have b := bill_le n (x::L).length (by simp)
    have g := md_gap a h.symm
    exact Nat.le_trans g (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_left _ _) b) _)

theorem excess_stable (hn : 5≤n) : stable n (excess n) := by
  intro A C _ a c w L h
  cases L with
  | nil => rw [h.nil];exact Nat.le_add_right _ _
  | cons x L =>
    have b := bill_le n (x::L).length (by simp)
    have g := opt_step hn a c w h
    have m := md_gap c h
    have := all_md a
    unfold excess
    omega
end BoardSpread
#print axioms BoardSpread.opt_stable
#print axioms BoardSpread.md_stable
#print axioms BoardSpread.excess_stable
