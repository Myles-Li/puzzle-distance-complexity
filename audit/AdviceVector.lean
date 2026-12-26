-- SPDX-License-Identifier: MIT
-- 每个尺寸各有一段长度 2^e 的等位长预算。按尺寸恢复所有拒绝计数，
-- 再拼成一个整数，得到对任何短建议串都不可见的切点向量。
import AdviceGrid
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace SizeGate.Diagonal.Grid
open Threshold Mode
variable {u e j h n i d m z b : Nat}

def digit (u z : Nat) : Nat → Nat
  | 0 => z%u
  | j+1 => digit u (z/u) j

theorem digit_low (pos : 0<u) (z j : Nat) : digit u z j<u := by
  induction j generalizing z with
  | zero => exact Nat.mod_lt _ pos
  | succ _ ih => exact ih _

def assemble (u : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r+1 => f 0+u*assemble u (fun j => f (j+1)) r

theorem assemble_digits (f : Nat → Nat) (pos : 0<u) (small : z<u^d)
    (same : ∀ j, j<d → f j=digit u z j) : assemble u f d=z := by
  induction d generalizing f z with
  | zero => simp [assemble] at *; omega
  | succ d ih =>
    have bound : z/u<u^d := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rwa [Nat.pow_succ] at small
    have hi := ih (fun j => f (j+1)) bound (fun j hj => same (j+1) (Nat.succ_lt_succ hj))
    rw [assemble,same _ (Nat.succ_pos _),hi,digit,Nat.mod_add_div]

-- j=0 用区间 [14,15)·2^e，j>0 用区间 [9,10)·2^(e+j) 的前 2^e 项。
def firstBudget (e j : Nat) := (if j=0 then 14 else 9)*2^(e+j)

theorem first_low (e j : Nat) :
    9*2^(e+j)≤firstBudget e j ∧ firstBudget e j≤14*2^(e+j) := by
  unfold firstBudget
  constructor <;> apply Nat.mul_le_mul_right <;> split <;> decide

theorem entry_width (e j b : Nat) (small : b<2^e) :
    width (firstBudget e j+b)=e+j+4 := by
  have le := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right e j)
  obtain ⟨l,u⟩ := first_low e j
  have eq : 2^(e+j+3)=2^(e+j)*8 := by rw [Nat.pow_add]
  have lo : 2^(e+j+3)≤firstBudget e j+b := by omega
  have hi : firstBudget e j+b<2^((e+j+3)+1) := by rw [Nat.pow_succ,eq]; omega
  rw [width,log_in_block lo hi]

def askAt (h e j b : Nat) := encode unary (h-j) (firstBudget e j+b)
theorem ask_length (fit : j≤h) (small : b<2^e) :
    (askAt h e j b).length=h+e+5 := by
  rw [askAt,unary_len,entry_width _ _ _ small]; omega

def noCount (R : Reader) (h e j : Nat) (v : Bits) : Nat → Nat
  | 0 => 0
  | k+1 => if R v (askAt h e j k) then noCount R h e j v k else noCount R h e j v k + 1

theorem count_true (R : Reader) (h e j : Nat) (v : Bits) (t k : Nat)
    (good : ∀ b, b<k → (R v (askAt h e j b)=true ↔ t≤b)) :
    noCount R h e j v k=min t k := by
  induction k with
  | zero => simp [noCount]
  | succ k ih =>
    rw [noCount,ih (fun b hb => good b (by omega))]
    have eq := good k (Nat.lt_succ_self _)
    split
    · rename_i yes
      have le := eq.mp yes
      rw [Nat.min_eq_left le,Nat.min_eq_left (Nat.le_succ_of_le le)]
    rename_i no
    have gt : k<t := Nat.lt_of_not_ge (fun h => no (eq.mpr h))
    rw [Nat.min_eq_right (Nat.le_of_lt gt),Nat.min_eq_right gt]

end SizeGate.Diagonal.Grid

namespace SizeGate.Diagonal.Grid
open Threshold Mode

def sample (R : Reader) (h e d : Nat) (v : Bits) :=
  assemble (2^e) (fun j => noCount R h e j v (2^e)) d
def hole (R : Reader) (h e d : Nat) :=
  absent ((2^e)^d) ((short (d*e)).map (sample R h e d))

theorem missing (R : Reader) (h e d : Nat) :
    hole R h e d<(2^e)^d ∧
    hole R h e d∉(short (d*e)).map (sample R h e d) := by
  apply absent_ok
  rw [List.length_map,← Nat.pow_mul,Nat.mul_comm e d]
  have eq := short_len (d*e); omega

def target (R : Reader) (h e d j : Nat) :=
  firstBudget e j+digit (2^e) (hole R h e d) j

theorem vector_needs (R : Reader) (h e d : Nat) (D : Nat → Nat)
    (inside : ∀ j, j<d → 2≤h-j)
    (commit : ∀ j, j<d → D (h-j)=target R h e d j)
    (v : Bits) (good : Accurate D R (h+e+5) v) : d*e≤v.length := by
  obtain ⟨small,miss⟩ := missing R h e d
  have p : 0<2^e := Nat.pow_pos (by decide)
  have read : sample R h e d v=hole R h e d := by
    apply assemble_digits _ p small
    intro j hj
    have ok := inside j hj
    let z := digit (2^e) (hole R h e d) j
    have cmp : ∀ b, b<2^e → (R v (askAt h e j b)=true ↔ z≤b) := by
      intro b hb
      rw [good _ (ask_length (by omega : j≤h) hb)]
      simp only [askAt,Gate,parse_code unary _ _ ok,threshold,commit j hj,target,z]
      omega
    rw [count_true _ _ _ _ _ _ _ cmp,Nat.min_eq_left (Nat.le_of_lt (digit_low p _ _))]
  apply Nat.le_of_not_gt
  intro bad
  exact miss (List.mem_map.mpr ⟨v,(short_mem _ _).mpr bad,read⟩)

end SizeGate.Diagonal.Grid
#print axioms SizeGate.Diagonal.Grid.assemble_digits
#print axioms SizeGate.Diagonal.Grid.vector_needs
