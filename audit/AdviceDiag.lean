-- SPDX-License-Identifier: MIT
-- 同一数表对抗任何给定的可数解码器族，每台机器在无穷多个长度上失配。
import AdviceCount
set_option maxHeartbeats 750000
namespace SizeGate.Diagonal
open Threshold Mode
abbrev Family := Nat → Reader

theorem small_two (k : Nat) : k<2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem log_in_block {r x : Nat} (a : 2^r≤x) (b : x<2^(r+1)) : x.log2=r := by
  have nz : x≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) a)
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.log2_lt nz).mpr b)) ((Nat.le_log2 nz).mpr a)

theorem log_pow (r : Nat) : (2^r).log2=r :=
  log_in_block (Nat.le_refl _) (Nat.pow_lt_pow_of_lt (by decide) (Nat.lt_succ_self _))

-- r=2^h+i 选第 i 台解码器，0≤i<2^h。
def index (r : Nat) := r-2^r.log2
theorem indexed (i b : Nat) : ∃ r, b<r ∧ index r=i := by
  let h := i+b
  have e : h<2^h := small_two h
  have sm : i<2^h := Nat.lt_of_le_of_lt (Nat.le_add_right i b) e
  have bg : b<2^h := Nat.lt_of_le_of_lt (Nat.le_add_left b i) e
  have k : (2^h+i).log2=h := log_in_block (Nat.le_add_right _ _) (by rw [Nat.pow_succ]; omega)
  exact ⟨2^h+i,by omega,by unfold index; rw [k]; omega⟩

def offset (F : Family) (a r : Nat) :=
  hiddenOffset (F (index r)) (2^r) (a*r)
def anchor (F : Family) (a r : Nat) := 4*2^(a*r) + offset F a r

theorem anchor_bounds (F : Family) (a r : Nat) :
    4*2^(a*r) ≤ anchor F a r ∧ anchor F a r < 5*2^(a*r) := by
  have b : offset F a r<2^(a*r) := offset_range _ _ _
  unfold anchor; omega

def page (a r : Nat) := 2^r+a*r+4
theorem page_width (a r : Nat) : width (page a r)≤r+(a+5) := by
  have hr := small_two r
  have hp := Nat.pow_pos (a:=2) (n:=r) (by decide)
  have le := Nat.mul_le_mul_left a (Nat.le_of_lt hr)
  have u := Nat.mul_lt_mul_of_pos_right (small_two (a+5)) hp
  rw [Nat.add_mul] at u
  apply width_le _ (by omega)
  rw [Nat.pow_add,Nat.mul_comm (2^r)]
  unfold page
  omega

def Accurate (D : Nat → Nat) (R : Reader) (m : Nat) (v : Bits) :=
  ∀ w : Tape, w.length=m → (R v w=true ↔ Gate (threshold D) unary w)

-- 偏移值 t 在 [0,2^(a*r))。每台机器在一些任意大的 m 上至少需要
-- a·(width m-a-5) 位建议。机器无需满足任何时间限制。
theorem diagonal {D : Nat → Nat} {F : Family} {a : Nat}
    (locked : ∀ r, D (2^r)=anchor F a r) (i b : Nat) :
    ∃ m, b<m ∧ ∀ v, Accurate D (F i) m v → a*(width m-a-5)≤v.length := by
  obtain ⟨r,br,idx⟩ := indexed i b
  have en := small_two r
  refine ⟨page a r,Nat.lt_of_lt_of_le (Nat.lt_trans br en) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),?_⟩
  intro v good
  have val := locked r
  unfold anchor offset at val
  rw [idx] at val
  have low := needs (F i) (2^r) (a*r) (by omega) D val v good
  have pw := page_width a r
  exact Nat.le_trans (Nat.mul_le_mul_left a (by omega : width (page a r)-a-5≤r)) low

end SizeGate.Diagonal
#print axioms SizeGate.Diagonal.indexed
#print axioms SizeGate.Diagonal.diagonal
