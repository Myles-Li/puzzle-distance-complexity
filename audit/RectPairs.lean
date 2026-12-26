-- SPDX-License-Identifier: MIT
-- 从单行交换子、相邻行对和一个固定直角交换子，构造任意一对换位。
import RectSweep
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
namespace Rect
open P
variable {m n t : Nat}

def zero (h : 2 ≤ n) : Fin n := ⟨0,by omega⟩
def one (h : 2 ≤ n) : Fin n := ⟨1,by omega⟩
theorem zero_ne (h : 2 ≤ n) : zero h≠one h := by
  intro e
  have d : (0:Nat)=1 := congrArg Fin.val e
  contradiction
theorem rot_zero (h : 2 ≤ n) : rot h (zero h)=one h := by
  apply Fin.ext
  change TorusSweep.next n 0=1
  simp [TorusSweep.next,TorusSweep.roll,show 1<n by omega]

theorem pred_pos (h : 2 ≤ n) (i : Fin n) (hi : 0<i.val) :
    ((rot h).rev i).val+1=i.val := by
  change TorusSweep.previous n i.val+1=i.val
  simp [TorusSweep.previous,Nat.ne_of_gt hi]; omega

-- 共轭把一对不同点送到另一对不同点。
theorem map_pair {X : Type} [DecidableEq X] {x y a b : X} (h : x≠y) (g : a≠b) :
    ∃ p : P X, p x=a ∧ p y=b := by
  let s := sw x a
  have sy : s y≠a := fun e => h (s.inj ((show s x=a from sw_left x a).trans e.symm))
  refine ⟨sw (s y) b * s,?_,?_⟩
  · rw [mul_apply,show s x=a from sw_left _ _,sw_other (Ne.symm sy) g]
  rw [mul_apply,sw_left]

theorem row_sw_cost (hm : 2 ≤ m) (hn : 2 ≤ n) (i : Fin m)
    {x y a b : Fin n} (h : x≠y) (g : a≠b) :
    Short (12*n) (R i (sw x y)*R i (sw a b)) := by
  obtain ⟨p,ha,hb⟩ := map_pair g h
  have e : comm (sw a b) p.rev=sw x y*sw a b := by
    unfold comm
    rw [rev_rev,sw_rev,sw_comm p,ha,hb,assoc _ p p.rev,cancel_rev,mul_one]
  rw [← R_mul,← e]
  exact comm_cost hm hn i _ _

-- 将同一个换位沿相邻行逐段传递到第零行。
theorem lift_row (hm : 2 ≤ m) (hn : 2 ≤ n) (i : Fin m) (x y : Fin n) :
    Short (i.val*(4*n)) (R i (sw x y)*R (zero hm) (sw x y)) := by
  generalize hv : i.val=t
  induction t generalizing i with
  | zero =>
    have e : i=zero hm := Fin.ext hv
    rw [e,← R_mul,sw_sq,R_one]
    exact .empty _
  | succ t ih =>
    have e : ((rot hm).rev i).val=t := by
      have := pred_pos hm i (by omega); omega
    have w := (pair_cost hm hn i (sw x y)).mul (ih _ e)
    simp only [twin,sw_rev] at w
    rw [assoc,← assoc (R ((rot hm).rev i) _),← R_mul,sw_sq,R_one,one_mul] at w
    exact w.extend (by rw [Nat.succ_mul t (4*n)]; omega)

def href (hm : 2 ≤ m) (hn : 2 ≤ n) : Board m n :=
  R (zero hm) (sw (zero hn) (one hn))
def vref (hm : 2 ≤ m) (hn : 2 ≤ n) : Board m n :=
  C (zero hn) (sw (zero hm) (one hm))
@[simp] theorem href_sq (hm : 2 ≤ m) (hn : 2 ≤ n) : href hm hn*href hm hn=1 := by
  unfold href; rw [← R_mul,sw_sq,R_one]
@[simp] theorem vref_sq (hm : 2 ≤ m) (hn : 2 ≤ n) : vref hm hn*vref hm hn=1 := by
  unfold vref; rw [← C_mul,sw_sq,C_one]
@[simp] theorem href_rev (hm : 2 ≤ m) (hn : 2 ≤ n) : (href hm hn).rev=href hm hn := by
  simp [href]
@[simp] theorem vref_rev (hm : 2 ≤ m) (hn : 2 ≤ n) : (vref hm hn).rev=vref hm hn := by
  simp [vref]

theorem n2 (hm : 2 ≤ m) (n : Nat) : 2*n≤m*n := Nat.mul_le_mul_right n hm

theorem row_ref (hm : 2 ≤ m) (hn : 2 ≤ n) (i : Fin m) {x y : Fin n} (e : x≠y) :
    Short (10*(m*n)) (R i (sw x y)*href hm hn) := by
  have w := (lift_row hm hn i x y).mul (row_sw_cost hm hn (zero hm) e (zero_ne hn))
  rw [assoc,← assoc (R (zero hm) _),← R_mul,sw_sq,R_one,one_mul] at w
  change Short _ (R i (sw x y)*R _ _)
  apply w.extend
  have h : i.val*(4*n) ≤ m*(4*n) := Nat.mul_le_mul_right _ (Nat.le_of_lt i.isLt)
  rw [Nat.mul_left_comm m 4] at h
  have := n2 hm n
  omega

theorem col_ref (hm : 2 ≤ m) (hn : 2 ≤ n) (j : Fin n) {x y : Fin m} (e : x≠y) :
    Short (10*(m*n)) (C j (sw x y)*vref hm hn) := by
  rw [Nat.mul_comm m n]
  exact (row_ref hn hm j e).transpose

end Rect
#print axioms Rect.row_ref
#print axioms Rect.col_ref
