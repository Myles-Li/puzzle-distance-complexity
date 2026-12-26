-- SPDX-License-Identifier: MIT
-- 绝对值随最高有效位严格超递增，即使输入位的正、负拷贝出现在同一字段。
import CutDet
set_option maxHeartbeats 1400000
namespace LiteralLength
variable {F : Field} {i j k s t e m : Nat}

def leading (F : Field) (i : Nat) : Nat → Nat
  | 0 => 0
  | s+1 => if useBit (F s) i=1 then s+1 else leading F i s

def mass (F : Field) (i : Nat) : Nat → Nat
  | 0 => 0
  | s+1 => mass F i s + useBit (F s) i * 2^s

theorem bit_abs (w : Wire) (i e : Nat) :
    (bitValue w i e).natAbs=useBit w i * 2^e := by
  rcases w with _|⟨j,b⟩
  · simp [bitValue,useBit]
  by_cases h : j=i
  · cases b <;> simp [bitValue,useBit,h,Cover.absTwo,Int.natAbs_neg]
  simp [bitValue,useBit,h]

theorem bit_off (w : Wire) (i e : Nat) (h : useBit w i ≠ 1) : bitValue w i e=0 := by
  rcases w with _|⟨j,b⟩
  · rfl
  simp [useBit] at h
  simp [bitValue,h]

theorem leading_le (F : Field) (i s : Nat) : leading F i s≤s := by
  induction s with
  | zero => exact Nat.le_refl _
  | succ s ih => rw [leading]; split <;>omega

theorem bound (F : Field) (i s : Nat) : (coeff F i s).natAbs≤mass F i s := by
  induction s with
  | zero => exact Nat.le_refl _
  | succ s ih =>
    rw [coeff,mass,←bit_abs]
    omega

theorem mass_le (F : Field) (i s : Nat) : mass F i s < 2^s := by
  induction s with
  | zero => exact Nat.zero_lt_succ _
  | succ s ih =>
    rw [mass,Nat.pow_succ]
    rcases F s with _|⟨j,_⟩
    · simp [useBit];omega
    by_cases h : j=i <;> simp [useBit,h] <;> omega

theorem leading_on (q : 0<leading F i s) : 0<(coeff F i s).natAbs := by
  induction s with
  | zero => exact False.elim (Nat.not_lt_zero _ q)
  | succ s ih =>
    rw [leading] at q
    rw [coeff]
    by_cases h : useBit (F s) i=1
    · have m := Nat.lt_of_le_of_lt (bound F i s) (mass_le F i s)
      have b := bit_abs (F s) i s
      rw [h,Nat.one_mul] at b
      omega
    rw [if_neg h] at q
    rw [bit_off _ _ _ h,Int.add_zero]
    exact ih q

end LiteralLength
namespace LiteralLength
variable {F : Field} {i j k s t e m : Nat}

theorem one_wire (w : Wire) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    useBit w i + useBit w j + useBit w k ≤ 1 := by
  rcases w with _|⟨z,_⟩
  · exact Nat.zero_le _
  simp only [useBit]
  split <;> split <;> split <;> omega

theorem three (F : Field) (s : Nat) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    (coeff F i s).natAbs+(coeff F j s).natAbs+(coeff F k s).natAbs<2^s := by
  have all : mass F i s+mass F j s+mass F k s<2^s := by
    induction s with
    | zero => exact Nat.zero_lt_succ _
    | succ s ih =>
      rw [mass,mass,mass,Nat.pow_succ]
      have e := Nat.mul_le_mul_right (2^s) (one_wire (F s) ij ik jk)
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at e
      omega
  have a := bound F i s
  have b := bound F j s
  have c := bound F k s
  omega

theorem dominate (p : leading F i s<leading F j s)
    (q : leading F j s<leading F k s) :
    (coeff F i s).natAbs+(coeff F j s).natAbs<(coeff F k s).natAbs := by
  have ij : i≠j := fun h => by subst j;omega
  have ik : i≠k := fun h => by subst k;omega
  have jk : j≠k := fun h => by subst k;omega
  induction s with
  | zero => exact False.elim (Nat.not_lt_zero _ p)
  | succ s ih =>
    have c := leading_le F k (s+1)
    have j0 : useBit (F s) j≠1 := by intro h;rw [leading,if_pos h] at q;omega
    have i0 : useBit (F s) i≠1 := by intro h;rw [leading,if_pos h] at p;omega
    rw [coeff,coeff,coeff,bit_off _ _ _ i0,bit_off _ _ _ j0,Int.add_zero,Int.add_zero]
    by_cases k1 : useBit (F s) k=1
    · have big := bit_abs (F s) k s
      rw [k1,Nat.one_mul] at big
      have small := three F s ij ik jk
      omega
    rw [bit_off _ _ _ k1,Int.add_zero]
    rw [leading,if_neg i0,leading,if_neg j0] at p
    rw [leading,if_neg j0,leading,if_neg k1] at q
    exact ih p q

end LiteralLength
#print axioms LiteralLength.dominate
namespace LiteralLength
variable {F : Field} {i j k s n : Nat}

theorem larger (p : leading F i s<leading F j s) :
    (coeff F i s).natAbs<(coeff F j s).natAbs := by
  have ij : i≠j := fun h => by subst j;omega
  induction s with
  | zero => exact False.elim (Nat.not_lt_zero _ p)
  | succ s ih =>
    have c := leading_le F j (s+1)
    have i0 : useBit (F s) i≠1 := by intro h;rw [leading,if_pos h] at p;omega
    rw [coeff,coeff,bit_off _ _ _ i0,Int.add_zero]
    by_cases j1 : useBit (F s) j=1
    · have big := bit_abs (F s) j s
      rw [j1,Nat.one_mul] at big
      have small := three F s ij (by omega : i≠i+j+1) (by omega : j≠i+j+1)
      omega
    rw [bit_off _ _ _ j1,Int.add_zero]
    rw [leading,if_neg i0,leading,if_neg j1] at p
    exact ih p

def Ordered (F : Field) (s n : Nat) :=
  (∀ i, i<n → 0<leading F i s) ∧
  (∀ i j, i<j → j<n → leading F i s<leading F j s)

theorem Ordered.jump (ord : Ordered F s n) (hi : i<n) (gap : j+4≤i) :
    4*(coeff F j s).natAbs≤(coeff F i s).natAbs := by
  have u := ord.2 j (j+1) (by omega) (by omega)
  have v := ord.2 (j+1) (j+2) (by omega) (by omega)
  have w := ord.2 (j+2) (j+3) (by omega) (by omega)
  have z := ord.2 (j+3) i (by omega) hi
  have a := larger u
  have b := dominate u v
  have c := larger w
  have d := dominate w z
  omega

end LiteralLength
#print axioms LiteralLength.Ordered.jump
