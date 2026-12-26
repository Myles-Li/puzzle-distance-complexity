-- SPDX-License-Identifier: MIT
-- 删去系数为零的变量后，极值区间仍包含在原始字段的取值区间内。
import CutSort
set_option maxHeartbeats 1200000
namespace LiteralLength
variable {F : Field} {f : Nat → Nat} {s m n : Nat}

theorem gather (g : Nat → Nat) (inj : Injective n f) (ok : ∀ i, i<n → f i<m) :
    sum n (fun i => g (f i))≤sum m g := by
  have one (i : Nat) (hi : i<n) :
      g (f i)=sum m (fun j => g j*(if f i=j then 1 else 0)) := by
    have h := sum_congr (n:=m) (f:=fun j => g j*(if f i=j then 1 else 0))
      (g:=fun j => g (f i)*(if f i=j then 1 else 0)) (fun j _ => by
        by_cases e : f i=j
        · subst j;rfl
        simp [e])
    rw [h,sum_mul,lone,if_pos (ok i hi),Nat.mul_one]
  rw [sum_congr one,sum_comm]
  apply sum_le
  intro j _
  dsimp only
  rw [sum_mul]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (preimages inj j)) (Nat.le_of_eq (Nat.mul_one _))

def negPart (x : Int) := if x<0 then x.natAbs else 0
def posPart (x : Int) := if x<0 then 0 else x.natAbs

theorem left_sum (F : Field) (s n : Nat) :
    lowEnd F s n= -↑(sum n (fun i => negPart (read F s i))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lowEnd,ih,sum,Int.ofNat_add,negPart]
    split <;>omega

theorem right_sum (F : Field) (s n : Nat) :
    highEnd F s n= ↑(sum n (fun i => posPart (read F s i))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [highEnd,ih,sum,Int.ofNat_add,posPart]
    split <;>omega

theorem shrink (p : IndexOrder F s m f) (h : n≤m) :
    lowEnd F s m≤lowEnd (pull m f F) s n ∧ highEnd (pull m f F) s n≤highEnd F s m := by
  have sub (g : Int → Nat) :
      sum n (fun i => g (read (pull m f F) s i)) ≤ sum m (fun i => g (read F s i)) := by
    apply Nat.le_trans _ (gather _ (f:=f) (n:=n)
      (fun i j hi hj => p.inj i j (by omega) (by omega)) (fun i hi => p.valid i (by omega)))
    apply Nat.le_of_eq
    apply sum_congr
    intro i hi
    dsimp only [read]
    rw [coeff_pull p.inj (by omega : i<m)]
  have a := sub negPart
  have b := sub posPart
  rw [left_sum,left_sum,right_sum,right_sum]
  omega
end LiteralLength
#print axioms LiteralLength.shrink
