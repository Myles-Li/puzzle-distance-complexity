-- SPDX-License-Identifier: MIT
-- 直接陈述加强后的数量级。用五次方清掉分数指数，门槛与指数的界中不再有辅助尺度。
import AvgTwelve
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux
open Ticket.Fold.Unit

variable {n u d : Nat}

private theorem fifth_le {x y : Nat} (e : x^5≤y^5) : x≤y := by
  apply Nat.le_of_not_gt
  intro bad
  have strict := Nat.mul_lt_mul_of_pos_left bad (Nat.pow_pos (show 0<x by omega) (n:=4))
  have m := Nat.mul_le_mul_right y (Nat.pow_le_pow_left (Nat.le_of_lt bad) 4)
  rw [show 5=4+1 by decide,Nat.pow_succ,Nat.pow_succ y] at e
  exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt m strict) e

private theorem level_bound (hn : 5≤n) (lo : u^20≤n) (hi : n<(u+1)^20) :
    0<u ∧ logWidth (u+1)≤n.log2+2 := by
  have p : 0<u := by
    by_cases up : u=0
    · rw [up] at hi
      simp at hi
      omega
    omega
  have small := Nat.le_trans (Nat.pow_le_pow_right p (show 1≤20 by decide)) lo
  rw [Nat.pow_one] at small
  have x : n<2^(n.log2+1) := Nat.lt_log2_self
  have lt : u+1<2^(n.log2+2) := by
    rw [show n.log2+2=(n.log2+1)+1 by omega,Nat.pow_succ]
    omega
  exact ⟨p,(Nat.log2_lt (Nat.succ_ne_zero u)).mpr lt⟩

private def scale (n u : Nat) := n*((u+1)^28*(n.log2+2)^5)

private theorem scale_pow (n u : Nat) : scale n u ^5 =
    n^5*((u+1)^20)^7*(n.log2+2)^25 := by
  rw [scale,Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_assoc]

private theorem cap_bound (hn : 5≤n) (lo : u^20≤n) (hi : n<(u+1)^20)
    (ord : d^5≤C^5*(n^12*(n.log2+2)^25)) :
    cap n d (u+1) 28 ((logWidth (u+1))^5) ≤ (2*C+132001)*scale n u := by
  have small : n^12*(n.log2+2)^25 ≤ scale n u ^5 := by
    rw [scale_pow,show 12=5+7 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hi) 7))
  have di : d ≤ C*scale n u := by
    apply fifth_le
    rw [Nat.mul_pow]
    exact Nat.le_trans ord (Nat.mul_le_mul_left _ small)
  obtain ⟨_,l⟩ := level_bound hn lo hi
  have width : n*((u+1)^28*logWidth (u+1)^5)≤scale n u :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 5))
  have pos : 0<scale n u :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  rw [cap,Nat.add_mul (2*C) 132001,Nat.mul_assoc 2,Nat.mul_assoc 132000]
  omega


def limitC := (2*C+132001)*2^28

private theorem scale_upper (hn : 5≤n) (lo : u^20≤n) (hi : n<(u+1)^20) :
    scale n u ^5 ≤ (2^28)^5*(n^12*(n.log2+2)^25) := by
  have up := (level_bound hn lo hi).1
  have x : (u+1)^20 ≤ 2^20*n := by
    have h := Nat.pow_le_pow_left (show u+1≤2*u by omega) 20
    rw [Nat.mul_pow] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left _ lo)
  rw [scale_pow]
  refine Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left (n^5) (Nat.pow_le_pow_left x 7))) (Nat.le_of_eq ?_)
  rw [Nat.mul_pow,←Nat.pow_mul,show 12=5+7 by decide,Nat.pow_add]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

private theorem exp_lower (hi : n<(u+1)^20) (l : n.log2+1≤20*logWidth (u+1)) :
    n^4*(n.log2+1)^50 ≤ 20^50*((u+1)^16*logWidth (u+1)^10)^5 := by
  refine Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_lt hi) 4)
    (Nat.pow_le_pow_left l 50)) (Nat.le_of_eq ?_)
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
      show 20*4=80 by decide,show 10*5=50 by decide]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

-- D 是余量门槛，E 是失败率中 2 的指数。数量级仅含输入边长与常数。
theorem explicit_tail (n : Nat) (hn : 5≤n) :
    (∃ M B, Roster (Regular n) M B) ∧
    ∃ D E : Nat,
      D^5≤limitC^5*(n^12*(n.log2+2)^25) ∧
      n^4*(n.log2+1)^50≤20^50*E^5 ∧
      ∀ M B, Roster (Regular n) M B →
        0<readers n M B ∧
        2^E * weighted n M B (fun A =>
          if rawMD n A+D<opt n A then 1 else 0) ≤ 8*readers n M B := by
  obtain ⟨ex,u,d,lo,hi,ord,l,tail⟩ := fold_tail n hn
  refine ⟨ex,cap n d (u+1) 28 ((logWidth (u+1))^5),
    (u+1)^16*logWidth (u+1)^10,?_,exp_lower hi l,tail⟩
  refine Nat.le_trans (Nat.pow_le_pow_left (cap_bound hn lo hi ord) 5) ?_
  rw [limitC,Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (scale_upper hn lo hi)

end BoardSpread
#print axioms BoardSpread.explicit_tail
