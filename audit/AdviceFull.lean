-- SPDX-License-Identifier: MIT
-- 只假定上下增长界时，定长建议的首项系数 (s+t+1)a 可由可计算数表达到。
-- 全部选择通过有限搜索，表在各二进制长度段独立构造。
import AdviceVector
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
namespace SizeGate.Diagonal.Grid
open Threshold Mode
variable {a s t w j r e : Nat}

theorem target_range (R : Reader) (h e d : Nat) (wide : 1≤w) (slot : j≤w) :
    12*2^e ≤ target R h e d j ∧ target R h e d j ≤ 10*2^(e+w) := by
  have pos : 0<2^e := Nat.pow_pos (by decide)
  have length := digit_low pos (hole R h e d) j
  unfold target firstBudget
  by_cases start : j=0
  · have hi := Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_left wide e)
    rw [Nat.pow_succ] at hi
    rw [if_pos start,start,Nat.add_zero]
    rw [start] at length
    omega
  have lo := Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.add_le_add_left (by omega : 1≤j) e)
  rw [Nat.pow_succ] at lo
  have hi := Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_left slot e)
  rw [if_neg start]
  omega

def exponent (a s r : Nat) := a*r-s-3
theorem exp_ok (ha : 2≤a) (stage : start a (s+t)≤r) :
    exponent a s r+3+s=a*r := by
  have low : s+4≤start a (s+t) := Nat.add_le_add_right
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) _
  have full := Nat.mul_le_mul_right r (show 1≤a by omega)
  rw [Nat.one_mul] at full
  unfold exponent
  omega

def block (F : Family) (a s t r j : Nat) :=
  target (F (index r)) (peak a r) (exponent a s r) (cells s t) j

theorem block_fit (F : Family) (ha : 2≤a) (wide : 1≤s+t)
    (stage : start a (s+t)≤r) (slot : j≤s+t) :
    let n := peak a r-j
    n^a≤2^s*block F a s t r j ∧ block F a s t r j ≤ 2^t*n^a := by
  let e := exponent a s r
  have eq : e+3+s=a*r := exp_ok ha stage
  have eq1 : 2^(a*r)=(2^s*2^e)*8 := by
    rw [← eq,show e+3+s=s+e+3 by omega,Nat.pow_add,Nat.pow_add]
  have eq2 : 2^t*2^(a*r)=2^(e+(s+t))*8 := by
    rw [← Nat.pow_add,← eq,show t+(e+3+s)=e+(s+t)+3 by omega,Nat.pow_add]
  obtain ⟨_,_,_,minn,maxn⟩ := window ha stage slot
  have low : 12*2^e≤block F a s t r j := (target_range _ _ _ _ wide slot).1
  have high : block F a s t r j≤10*2^(e+(s+t)) := (target_range _ _ _ _ wide slot).2
  have left := Nat.mul_le_mul_left (2^s) low
  rw [Nat.mul_left_comm (2^s) 12] at left
  have right := Nat.mul_le_mul_left (2^t) minn
  rw [Nat.mul_left_comm (2^t) 5,Nat.mul_left_comm (2^t) 4,eq2] at right
  rw [eq1] at maxn
  dsimp only; omega

end SizeGate.Diagonal.Grid

namespace SizeGate.Diagonal.Grid
open Threshold Mode
variable {a s t w j r : Nat}

def table (F : Family) (a s t n : Nat) :=
  let r := n.log2
  if start a (s+t)≤r ∧ n≤peak a r ∧ peak a r-n≤s+t
    then block F a s t r (peak a r-n)
    else n^a

theorem bounds (F : Family) (ha : 2≤a) (wide : 1≤s+t) :
    Lower (table F a s t) a s ∧ Upper (table F a s t) a t := by
  have both (n : Nat) :
      n^a≤2^s*table F a s t n ∧ table F a s t n≤2^t*n^a := by
    simp only [table]
    split
    · rename_i ok
      obtain ⟨stage,le,slot⟩ := ok
      have proof := block_fit F ha wide stage slot
      dsimp only at proof
      rw [Nat.sub_sub_self le] at proof
      exact proof
    constructor
    · exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  exact ⟨fun n _ => (both n).1,fun n _ => (both n).2⟩

theorem commit (F : Family) (ha : 2≤a) (stage : start a (s+t)≤r)
    (slot : j<cells s t) :
    table F a s t (peak a r-j)=block F a s t r j := by
  have small : j≤s+t := Nat.le_of_lt_succ slot
  obtain ⟨pos,le,lt,_⟩ := window ha stage small
  have keep : (peak a r-j).log2=r := log_in_block le lt
  have back : peak a r-(peak a r-j)=j := Nat.sub_sub_self (by omega)
  simp only [table,keep,back]
  exact if_pos ⟨stage,Nat.sub_le _ _,small⟩

def pageSize (a s r : Nat) := peak a r+exponent a s r+5

theorem bound_width (ha : 2≤a) (s r : Nat) :
    width (pageSize a s r)≤r+(a+7) := by
  have top := (peak_spec ha r).2.1
  rw [Nat.pow_succ] at top
  have scale := small_two r
  have exp : exponent a s r≤a*2^r :=
    Nat.le_trans (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _) : exponent a s r≤a*r)
      (Nat.mul_le_mul_left a (Nat.le_of_lt scale))
  have pos : 0<2^r := Nat.pow_pos (by decide)
  have high := Nat.mul_lt_mul_of_pos_right (small_two (a+7)) pos
  rw [Nat.add_mul] at high
  apply width_le _ (by omega)
  rw [Nat.pow_add,Nat.mul_comm (2^r)]
  unfold pageSize; omega

end SizeGate.Diagonal.Grid

namespace SizeGate.Diagonal.Grid
open Threshold Mode
variable {a s t r : Nat}

theorem exact_page (F : Family) (ha : 2≤a) (stage : start a (s+t)≤r)
    (v : Bits) (correct : Accurate (table F a s t) (F (index r)) (pageSize a s r) v) :
    cells s t*exponent a s r≤v.length := by
  apply vector_needs (F (index r)) (peak a r) (exponent a s r) (cells s t)
    (table F a s t) _ _ _ correct
  · intro j slot; exact (window ha stage (Nat.le_of_lt_succ slot)).1
  intro j slot; exact commit F ha stage slot

def offsetPrice (a s t : Nat) := cells s t*(a*(a+7)+s+3)

theorem hard (F : Family) (ha : 2≤a) (s t i b : Nat) :
    ∃ m, b<m ∧ ∀ v, Accurate (table F a s t) (F i) m v →
      (s+t+1)*a*width m ≤ v.length+offsetPrice a s t := by
  obtain ⟨r,big,idx⟩ := indexed i (b+start a (s+t))
  have stage : start a (s+t)≤r := by omega
  have top := (peak_spec ha r).1
  have above := small_two r
  refine ⟨pageSize a s r,by unfold pageSize; omega,?_⟩
  intro v correct
  rw [← idx] at correct
  have need := exact_page F ha stage v correct
  have cost := Nat.mul_le_mul_left a (bound_width ha s r)
  rw [Nat.mul_add] at cost
  have exactExp := exp_ok ha stage
  have cap : a*width (pageSize a s r)≤exponent a s r+(a*(a+7)+s+3) := by omega
  have q := Nat.mul_le_mul_left (cells s t) cap
  rw [Nat.mul_add,← Nat.mul_assoc] at q
  exact Nat.le_trans q (Nat.add_le_add_right need _)

theorem growth_sharp (F : Family) (ha : 2≤a) (wide : 1≤s+t) :
    ∃ D : Nat → Nat, Lower D a s ∧ Upper D a t ∧
    (∀ m, ∃ v, v.length=adviceLen a s t m ∧ Accurate D (readAdvice a s t) m v) ∧
    (∀ i b : Nat, ∃ m, b<m ∧ ∀ v, Accurate D (F i) m v →
      (s+t+1)*a*width m≤v.length+offsetPrice a s t) := by
  obtain ⟨lo,hi⟩ := bounds F ha wide
  exact ⟨table F a s t,lo,hi,answer lo hi,hard F ha s t⟩

end SizeGate.Diagonal.Grid
#print axioms SizeGate.Diagonal.Grid.bounds
#print axioms SizeGate.Diagonal.Grid.exact_page
#print axioms SizeGate.Diagonal.Grid.growth_sharp
