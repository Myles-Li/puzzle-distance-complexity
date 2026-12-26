-- SPDX-License-Identifier: MIT
-- 对每个自由位前缀，求所有选择形成的精确外包区间。每加入一个更大变量便分成两个不相交子区间。
import CutDom
set_option maxHeartbeats 1400000
namespace LiteralLength
variable {F : Field} {s i j n q : Nat} {c x y : Int}

def lowEnd (F : Field) (s : Nat) : Nat → Int
  | 0 => 0
  | i+1 => lowEnd F s i + if read F s i<0 then read F s i else 0

def highEnd (F : Field) (s : Nat) : Nat → Int
  | 0 => 0
  | i+1 => highEnd F s i + if read F s i<0 then 0 else read F s i

theorem spread (F : Field) (s n : Nat) :
    highEnd F s n-lowEnd F s n=(size F s n:Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold size at *
    rw [highEnd,lowEnd,sum,Int.ofNat_add]
    split <;>omega

def Within (F : Field) (s n : Nat) (x : Int) :=
  lowEnd F s n≤x ∧ x≤highEnd F s n

theorem Within.stay (p : Within F s n x) : Within F s (n+1) x := by
  unfold Within at *
  rw [lowEnd,highEnd]
  split <;>omega

theorem Within.add (p : Within F s n x) : Within F s (n+1) (x+read F s n) := by
  unfold Within at *
  rw [lowEnd,highEnd]
  split <;>omega

theorem Within.grow (p : Within F s i x) (h : i≤n) : Within F s n x := by
  induction n with
  | zero => rw [show i=0 by omega] at p;exact p
  | succ n ih =>
    by_cases eq : i=n+1
    · rw [eq] at p;exact p
    exact (ih (by omega)).stay

theorem start (F : Field) (s n : Nat) : Within F s n 0 :=
  Within.grow (i:=0) ⟨Int.le_refl _,Int.le_refl _⟩ (Nat.zero_le _)

theorem once (hi : i<n) : Within F s n (read F s i) := by
  have p := ((start F s i).add).grow (n:=n) hi
  rwa [Int.zero_add] at p

theorem twice (hi : i<n) (hj : j<n) (ne : i≠j) :
    Within F s n (read F s i+read F s j) := by
  by_cases lt : i<j
  · exact (once lt).add.grow hj
  rw [Int.add_comm]
  exact (once (by omega : j<i)).add.grow hi

theorem splitRange (h : size F s n < (read F s n).natAbs) :
    highEnd F s n < lowEnd F s n + read F s n ∨
    highEnd F s n + read F s n < lowEnd F s n := by
  have := spread F s n
  omega
end LiteralLength
#print axioms LiteralLength.splitRange
