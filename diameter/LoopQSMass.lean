-- SPDX-License-Identifier: MIT
-- 一列只有至多两个普通关联位；合并后另一列是单点。此处不要求端点分离。
import LoopQSBase
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool} {n : Int}

theorem smallIndicator {vs : List Int} (d : distinct vs) (w : Int) :
    isum (fun u => bit u (w,w)) vs ≤1 := by
  have e : (fun u => bit u (w,w))=(fun u => if u=w then 1 else 0) := by
    funext u
    simp [bit]
  rw [e,isum_indicator d]
  split <;> omega

theorem heads_small (G : Net I) (x : I → Bool) (i : I)
    {vs : List Int} (d : distinct vs) :
    isum (fun u => bit u (G.headL x i)) vs + isum (fun u => bit u (G.headR x i)) vs ≤3 := by
  cases e : x i with
  | false =>
    have a := bit_sum_le d (G.headL x i)
    have b := smallIndicator d (G.dest i true)
    have q : G.headR x i=(G.dest i true,G.dest i true) := by simp [headR,e]
    rw [q]; omega
  | true =>
    have a := bit_sum_le d (G.headR x i)
    have b := smallIndicator d (G.dest i false)
    have q : G.headL x i=(G.dest i false,G.dest i false) := by simp [headL,e]
    rw [q]; omega

theorem lamp_mass (s : Slot) (rs : List Int) (own : Int → Int) :
    mass (fun r => lamp s (own r)) rs=isum (fun u => bit u s) (rs.map own) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [mass,List.map_cons,isum,ih,lamp,norm,if_pos (by have b:=binary_bit (own r) s; omega)]

theorem pair_mass (s t : Slot) (rs : List Int) (own : Int → Int) :
    mass (fun r => bit (own r) s-bit (own r) t) rs ≤
      isum (fun u => bit u s) (rs.map own) + isum (fun u => bit u t) (rs.map own) := by
  induction rs with
  | nil => exact Int.le_refl _
  | cons r rs ih =>
    have a := binary_bit (own r) s
    have b := binary_bit (own r) t
    rw [mass,List.map_cons,isum,isum,norm]
    split <;> omega

theorem signed_mass (G : Net I) (x : I → Bool) (n : Int)
    {rs : List Int} {own : Int → Int} (diff : distinct (rs.map own)) (c : Int) :
    mass (fun r => G.signedVec x n (own r) c) rs≤3 := by
  unfold signedVec
  rcases signed_cases G x (c%n).toNat with h|⟨s,h⟩|⟨i,h⟩
  · rw [h]
    have z : mass (fun r => zeroVec (own r)) rs=0 := by
      clear diff
      induction rs with
      | nil => rfl
      | cons r rs ih => rw [mass,ih]; rfl
    rw [z]; decide
  · simp only [h]
    rw [lamp_mass]
    exact Int.le_trans (bit_sum_le diff _) (by decide)
  simp only [h,signedLamp]
  exact Int.le_trans (pair_mass _ _ rs own) (heads_small G x i diff)

end LoopLock.Family.Net
#print axioms LoopLock.Family.Net.signed_mass

