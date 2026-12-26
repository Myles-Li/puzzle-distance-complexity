-- 足够大的尺寸下，全部保护检验失败的概率仍小于 1/u²。
import sparse.ScaleGuard
namespace Ticket.Scale
open SlideCore SharedGrid Freight Rated RatedLine
open Guide (checks)
variable {n u m d : Nat}

theorem pow64 (h : 16≤m) : 64*(m+1) ≤ 2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases v : m=15
    · subst m;decide
    have low := ih (by omega)
    rw [Nat.pow_succ];omega

theorem exp_safe (big : start≤u) : 8*u^35 ≤ 2^(minLoad u) := by
  let d := minLoad u
  let m := d/64
  have lm : 16≤m := by dsimp only [m,d,minLoad];unfold start at big;omega
  have x : u≤2^(12+m) := by
    have z := pow64 lm
    have l : u≤4096*(d+1) := by dsimp only [d,minLoad];omega
    rw [Nat.pow_add,show 2^12=4096 by decide];omega
  have v := Nat.pow_le_pow_left x 35
  have h : 3+(12+m)*35 ≤ d := by dsimp only [m] at lm ⊢;omega
  refine Nat.le_trans (Nat.mul_le_mul_left 8 v) ?_
  rw [←Nat.pow_mul,show 8=2^3 by decide,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) h

theorem estimate (x y : Nat) (p : 0<x) :
    y*(2*(x*(x*(x*2)))) + y*(2*((x*x)*2))≤8*(y*(x*x*x)) := by
  have l : x*x ≤ (x*x)*x := Nat.le_mul_of_pos_right _ p
  have m := Nat.mul_le_mul_left y l
  have a : y*(2*(x*(x*(x*2)))) = 4*(y*(x*x*x)) := by
    rw [show 4=2*2 by decide];simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have b : y*(2*((x*x)*2)) = 4*(y*(x*x)) := by
    rw [show 4=2*2 by decide];simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  omega

theorem Big.wide (e : Big n u) : (u*u)*checks (bins u) u (stages u)≤2^(minLoad u) := by
  rw [checks,burst_base]
  refine Nat.le_trans (Nat.mul_le_mul_left (u*u) (estimate (bins u) (base u) e.kpos))
    (Nat.le_trans (Nat.le_of_eq ?_) (exp_safe e.size))
  rw [Nat.mul_left_comm (u*u) 8,←Nat.pow_two u]
  unfold base bins
  simp only [←Nat.pow_add]


#print axioms Big.wide
end Ticket.Scale
