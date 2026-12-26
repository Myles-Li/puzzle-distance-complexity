-- SPDX-License-Identifier: MIT
-- 逐个变量选择同一个截断位，按绝对值累加所有配对。以下指标从零开始。
import CutResidue
set_option maxHeartbeats 1100000
namespace LiteralLength
variable {F G : Field} {s u i j n d q : Nat}

theorem cost_row (h : ∀ j, j<i+1-4 →
    2*(det F G s u i j).natAbs≤2^d ∧ 2^d≤32*(det F G s u i j).natAbs) :
    i+1-4 ≤ 32*(count G i u+count F i s) := by
  have p := sum_le (n:=i+1-4) (f:=fun _ => 2^d)
    (g:=fun j => 32*(low G F i j d u s+low F G i j d s u))
    (fun j hj => Nat.le_trans (h j hj).2
      (Nat.mul_le_mul_left _ (truncate F G s u i j d (h j hj).1)))
  rw [const,sum_mul,sum_add] at p
  have b := Nat.le_trans p (Nat.mul_le_mul_left _ (Nat.add_le_add
    (capacity G F i d u s _) (capacity F G i d s u _)))
  rw [←Nat.mul_add,Nat.mul_left_comm 32 (2^d),Nat.mul_comm (i+1-4)] at b
  exact Nat.le_of_mul_le_mul_left b (Nat.pow_pos (by decide))

theorem shift (n : Nat) (f : Nat → Nat) :
    sum (n+1) f=f 0+sum n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum,ih,sum, Nat.add_assoc]

theorem squared (h : ∀ i, i<n → i+1-4 ≤ 32*(count G i u+count F i s)) :
    (n-4)*(n-3) ≤ 64*(s+u) := by
  have p := sum_le (n:=n) h
  rw [sum_mul,sum_add] at p
  have b := Nat.le_trans p (Nat.mul_le_mul_left _ (Nat.add_le_add (width G u n) (width F s n)))
  have e := triangle (n+1)
  rw [shift,show n+1-5=n-4 by omega,show n+1-4=n-3 by omega] at e
  omega

end LiteralLength
#print axioms LiteralLength.cost_row
#print axioms LiteralLength.squared
