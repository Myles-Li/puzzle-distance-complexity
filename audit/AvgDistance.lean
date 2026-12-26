-- SPDX-License-Identifier: MIT
-- 若两盘只有 L 中位置的标签可能不同，曼哈顿和之差至多为 2n 乘清单长度。
import AvgShort
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

open SlideCore.Finishing
variable {n d : Nat} {A C : Board} {L : List Cell}

def fee (n : Nat) (p : Cell) : List Cell → Nat
  | [] => 0
  | x::xs => (if p=x then 2*n else 0)+fee n p xs

theorem included {p : Cell} (h : p∈L) : 2*n≤fee n p L := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|m
    · simp [fee];omega
    rw [fee];have := ih m;omega

theorem single_spot (x : Cell) : Whole n (fun p => if p=x then 2*n else 0) ≤ 2*n := by
  by_cases h : inside n x
  · exact Nat.le_of_eq (whole_spot h _)
  have eq : Whole n (fun p => if p=x then 2*n else 0)=0 := by
    refine Eq.trans (total_change (n*n) (g:=fun _ =>0) ?_) (zero_total _)
    intro i hi
    have ne : Freight.square n i≠x := fun e => h (e ▸ square_inside hi)
    exact if_neg ne
  rw [eq];exact Nat.zero_le _

theorem fees (n : Nat) (L : List Cell) :
    Whole n (fun p => fee n p L)≤2*n*L.length := by
  induction L with
  | nil => simp [fee,Whole,zero_total]
  | cons x xs ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    simp only [fee,Whole,total_add]
    exact Nat.add_le_add (single_spot _) ih

theorem md_gap (c : Regular n C) (h : diff L A C) :
    rawMD n C≤rawMD n A+2*n*L.length := by
  refine Nat.le_trans ?_ (Nat.add_le_add_left (fees n L) (rawMD n A))
  unfold rawMD Whole
  rw [←total_add]
  apply total_mono
  intro i hi
  let p := Freight.square n i
  by_cases eq : A p=C p
  · change nonBlank n p (C p)≤nonBlank n p (A p)+fee n p L
    rw [eq];omega
  have fee0 : 2*n≤fee n p L := included (h _ eq)
  have bound := dist_cap (square_inside hi) (c.board.valid _ (square_inside hi))
  have cap : nonBlank n p (C p)≤2*n := by
    unfold nonBlank
    split
    · exact Nat.zero_le _
    exact bound
  exact Nat.le_trans cap (Nat.le_trans fee0 (Nat.le_add_left _ _))

def spare (n t : Nat) := rate n*(2*t+5)+2*n*(2*t)

theorem transfer (hn : 5≤n) (a : wins n A) (c : Regular n C) (win : wins n C)
    (h : diff L A C) (lim : L.length≤2*d) :
    opt n A+rawMD n C≤rawMD n A+opt n C+spare n d := by
  obtain ⟨p,z,u⟩ := a
  obtain ⟨q,best⟩ := opt_spec win
  have step := opt_le ((jump_span hn (u.trans best.1.reverse) c h).trans best.1)
  have mg := md_gap c h
  have a1 := Nat.mul_le_mul_left (rate n) (Nat.add_le_add_right lim 5)
  have a2 := Nat.mul_le_mul_left (2*n) lim
  unfold spare;omega

end BoardSpread
#print axioms BoardSpread.transfer
