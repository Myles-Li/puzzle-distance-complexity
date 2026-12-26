-- SPDX-License-Identifier: MIT
-- 实际二进制字段从低位向高位书写。每位由常量、某个输入位或其取反驱动。
import CutCentral
set_option maxHeartbeats 1400000
namespace LiteralLength
variable {i m t s : Nat} {w : List Nat}

structure Digits where
  line : Field
  fixed : Nat → Bool
  len : Nat

namespace Digits
variable {A : Digits}

def readBit (z : Wire) (b : Bool) (w : List Nat) : Bool :=
  match z with
  | none => b
  | some (j,flip) => if j∈w then !flip else flip

def contribution (z : Wire) (b : Bool) (w : List Nat) (s : Nat) : Int :=
  if readBit z b w then 2^s else 0

def number (A : Digits) (w : List Nat) : Nat → Int
  | 0 => 0
  | s+1 => number A w s+contribution (A.line s) (A.fixed s) w s

def out (A : Digits) (w : List Nat) := A.number w A.len

theorem step (z : Wire) (b : Bool) (s : Nat) (off : i∉w) :
    contribution z b (i::w) s=contribution z b w s+bitValue z i s := by
  rcases z with _|⟨j,flip⟩
  · simp [contribution,readBit,bitValue]
  by_cases same : j=i
  · subst j
    cases flip <;>simp [contribution,readBit,bitValue,off] <;>omega
  simp [contribution,readBit,bitValue,List.mem_cons,same]

theorem attach (A : Digits) (s : Nat) (off : i∉w) :
    A.number (i::w) s=A.number w s+coeff A.line i s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [number,number,coeff,step _ _ _ off,ih]
    omega

theorem formula (A : Digits) (ok : dist w) :
    A.out w=A.out []+value A.line A.len w := by
  unfold out
  induction w with
  | nil => rw [value,Int.add_zero]
  | cons i w ih =>
    rw [attach A A.len ok.1,ih ok.2,value,read]
    omega

theorem nonnegative (A : Digits) (w : List Nat) : 0≤A.out w := by
  have h (s : Nat) : 0≤A.number w s := by
    induction s with
    | zero => exact Int.le_refl _
    | succ s ih =>
      rw [number,contribution]
      have hi : 0≤(2:Int)^s := by
        clear ih
        induction s with
        | zero => decide
        | succ s p =>
          rw [Int.pow_succ]
          exact Int.mul_nonneg p (by decide)
      split <;>omega
  exact h A.len

end Digits
end LiteralLength
#print axioms LiteralLength.Digits.formula
