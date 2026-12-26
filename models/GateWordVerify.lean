-- SPDX-License-Identifier: MIT
-- 两个量词都只量化比特串，长度界只依赖输入带总长。输入不合法时整式为假。
import GateWordSlide
import GateWordLoop
namespace SizeGate.Word
open Mode Threshold
set_option maxHeartbeats 1050000

inductive Kind where
  | slide | loop
  deriving DecidableEq

def cap : Kind → Nat → Nat
  | .slide,n => 2^64*n^3
  | .loop,n => 2^11*n^2

def task (d : Kind) (n : Nat) (h : 2≤n) : Game n :=
  match d with
  | .slide => Slide.game n
  | .loop => Loop.game h

noncomputable def radius : Kind → Nat → Nat
  | .slide => slider
  | .loop => loopover

theorem exact_task (d : Kind) {n k : Nat} (h : 2≤n) :
    threshold (radius d) n k ↔ (task d n h).Return (cap d n) (min k (cap d n)) := by
  cases d with
  | slide => exact Slide.correct h
  | loop => exact Loop.correct h

def ceiling : Mode → Nat → Nat
  | unary,m => m
  | binary,m => 2^m

def quota (d : Kind) (t : Mode) (m : Nat) := cap d (ceiling t m)
def lengthBound (d : Kind) (t : Mode) (m : Nat) := (m+3)*quota d t m

theorem monotone (d : Kind) {n m : Nat} (h : n≤m) : cap d n≤cap d m := by
  cases d
  · exact Nat.mul_le_mul_left (2^64) (Nat.pow_le_pow_left h 3)
  exact Nat.mul_le_mul_left (2^11) (Nat.pow_le_pow_left h 2)

theorem input_size {z : Tape} {t : Mode} {n k : Nat} (e : parse t z=some (n,k)) :
    2≤n ∧ width k≤z.length ∧ n≤ceiling t z.length ∧ block n≤z.length+3 := by
  obtain ⟨a,b,c,d⟩ := parsed_size e
  refine ⟨a,b,?_⟩
  cases t with
  | unary =>
    have sz := c rfl
    have sm := width_small n
    unfold block
    exact ⟨sz,by omega⟩
  | binary =>
    have sz := d rfl
    refine ⟨Nat.le_trans (Nat.le_of_lt (in_width n))
      (Nat.pow_le_pow_right (by decide) (show width n≤z.length by omega)),?_⟩
    unfold block
    omega

theorem capacity (d : Kind) {z : Tape} {t : Mode} {n k : Nat}
    (e : parse t z=some (n,k)) :
    block n*cap d n≤lengthBound d t z.length ∧
    block n*min k (cap d n)≤lengthBound d t z.length := by
  obtain ⟨_,_,a,b⟩ := input_size e
  have h := Nat.mul_le_mul b (monotone d a)
  exact ⟨h,Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)) h⟩

def execute (d : Kind) (t : Mode) (z : Tape) (u v : Bits) : Game.Report :=
  match parse t z with
  | none => ⟨false,0,0,false⟩
  | some (n,k) =>
    if h : 2≤n then (task d n h).test (cap d n) (min k (cap d n)) u v
    else ⟨false,0,0,false⟩

def verify (d : Kind) (t : Mode) (z : Tape) (u v : Bits) : Bool :=
  (execute d t z u v).accept

-- 主带、扰动带、复原带分开。第二条带非法才直接豁免，第一条带非法必须拒绝。
theorem verified (d : Kind) (t : Mode) (z : Tape) :
    Gate (threshold (radius d)) t z ↔
    ∀ u : Bits, u.length≤lengthBound d t z.length →
      ∃ v : Bits, v.length≤lengthBound d t z.length ∧ verify d t z u v=true := by
  unfold Gate verify execute
  cases p : parse t z with
  | none =>
    constructor
    · intro h; contradiction
    intro h
    obtain ⟨_,_,e⟩ := h [] (Nat.zero_le _)
    contradiction
  | some a =>
    obtain ⟨n,k⟩ := a
    have h := (input_size p).1
    have u := capacity d p
    simp only [dif_pos h]
    exact (exact_task d h).trans ((task d n h).binary_words u.1 u.2)

-- 针对每次成功解析，可直接使用真实长度上界，无须用所有输入的最大值填充。
theorem tight (d : Kind) {z : Tape} {t : Mode} {n k : Nat}
    (p : parse t z=some (n,k)) :
    Gate (threshold (radius d)) t z ↔
    ∀ u : Bits, u.length≤block n*cap d n →
      ∃ v : Bits, v.length≤block n*min k (cap d n) ∧ verify d t z u v=true := by
  have h := (input_size p).1
  simp only [Gate,verify,execute,p,dif_pos h]
  exact (exact_task d h).trans ((task d n h).binary_words (Nat.le_refl _) (Nat.le_refl _))

theorem slides (z : Tape) :
    Gate (threshold slider) unary z ↔
    ∀ u : Bits, u.length≤(z.length+3)*(2^64*z.length^3) →
    ∃ v : Bits, v.length≤(z.length+3)*(2^64*z.length^3) ∧
      verify .slide unary z u v=true := verified .slide unary z

theorem loops (z : Tape) :
    Gate (threshold loopover) unary z ↔
    ∀ u : Bits, u.length≤(z.length+3)*(2^11*z.length^2) →
    ∃ v : Bits, v.length≤(z.length+3)*(2^11*z.length^2) ∧
      verify .loop unary z u v=true := verified .loop unary z

#print axioms verified
#print axioms tight
#print axioms slides
#print axioms loops
end SizeGate.Word
