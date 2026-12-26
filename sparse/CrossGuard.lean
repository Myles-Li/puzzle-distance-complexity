-- 保护供给中心有四十四次幂的下界。每个小段的精确宽度都落在这里使用的两端界之内。
import sparse.CrossGap
import sparse.ScaleGuard
namespace Ticket.Fold.Unit.Big
open SlideCore SharedGrid Freight Rated
variable {n u x y z a c d w i j : Nat}
open Ticket.Scale (low_product low_productL low_productR)
open Ticket.Fold.Guide (supplyMean Margins)

theorem nonzero (e : Big n u) : 0<fail u := unit _ e.pos
theorem fail_low (e : Big n u) : 16384*fail u≤res u := by
  have z : 16384≤fail u := by have := e.large;have := e.unit_le (i:=2) (by decide);unfold fail;omega
  exact Nat.le_trans (Nat.mul_le_mul_right (fail u) z) (Nat.le_of_eq (Nat.pow_add u 2 2).symm)

theorem block_width (e : Big n u) : bins u≤16*(packets n u/stages u) := by
  have x := (Nat.div_lt_iff_lt_mul e.rpos).mp (Nat.lt_succ_self (packets n u/res u))
  have h := e.limits.1
  rw [base_eq] at h
  have v : bins u≤8*(packets n u/res u+1) := by
    apply times_le e.rpos
    rw [Nat.mul_assoc];exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.le_of_lt x))
  have := e.kbig;have := e.large
  unfold stages;omega

theorem block_low (e : Big n u) : 9*fail u ≤ packets n u/stages u := by
  have z : res u≤bins u := e.raise (by decide)
  have := e.fail_low;have := e.block_width;omega

theorem less (e : Big n u) : packets n u<2*base u := by
  have z := e.limits.2.2.1
  have c : 0<Reserve (res u) := by unfold Reserve;omega
  have non := Nat.mul_pos c c
  have full := Nat.mul_le_mul e.side_hi e.side_hi
  by_cases bad : 2*base u≤packets n u
  · have := Nat.mul_le_mul_right (2*base u) bad;omega
  omega

theorem per_high (e : Big n u) : packets n u/stages u+1≤2*bins u := by
  apply (Nat.div_lt_iff_lt_mul e.rpos).mpr
  rw [Nat.mul_assoc,←base_eq]
  exact e.less

theorem width (e : Big n u) : (packets n u/stages u+1)*res u≤limit u := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ e.per_high) (Nat.le_of_eq ?_)
  rw [limit,base_eq,Nat.mul_assoc]

theorem drift_high (e : Big n u) : packets n u/stages u+1≤drift u*walk u := by
  rw [drift,walk,Nat.mul_assoc,←Nat.pow_add]
  exact e.per_high

theorem load (e : Big n u) :
    u^44≤256*supplyMean (bins u) (res u) (packets n u) (packets n u/stages u) := by
  have h : base u≤4*(packets n u*2) := by have := e.limits.1;omega
  have u64 : bins u≤64*(packets n u/stages u/2) := by
    have := e.block_width;have := e.kbig;have := e.large;omega
  have left := low_productR (res u) (low_productL (res u) u64)
  have right := low_productR (res u*bins u) (low_productR (res u) h)
  have p : res u*bins u*res u*(base u*res u*(res u*bins u))=u^44 := by
    unfold res bins base;simp only [←Nat.pow_add]
  rw [←p]
  exact low_product left right

theorem margins (e : Big n u) :
    Margins n (bins u) (res u) (packets n u) (stages u) (minLoad u) (fail u) := by
  refine ⟨e.nonzero,e.block_low,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0<256 by decide)
  refine Nat.le_trans ?_ e.load
  have raw : 3072*(minLoad u+fail u)≤res u := by
    have := e.fail_low;unfold minLoad;omega
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ e.upper2))) ?_
  have edge := Nat.mul_le_mul_left (u^40) raw
  rw [show u^44=u^40*res u from Nat.pow_add u 40 4]
  refine Nat.le_trans (Nat.le_of_eq ?_) edge
  rw [show 3072=256*(3*4) by decide];ac_rfl

#print axioms margins
#print axioms drift_high
end Ticket.Fold.Unit.Big

