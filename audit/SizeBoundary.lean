-- SPDX-License-Identifier: MIT
-- 限制条件的独立检验。递增阶数本身不能阻断双二进制携带任意语言的信息。
import SizeBounds
set_option maxHeartbeats 750000
namespace SizeGate
open Mode Threshold

theorem pow_strict {m n a : Nat} (lt : m<n) (ha : 0<a) : m^a<n^a := by
  cases a with
  | zero => contradiction
  | succ a =>
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt lt) _))
      (Nat.mul_lt_mul_of_pos_left lt (Nat.pow_pos (by omega)))

def wrap (x : Bits) := value (true::false::x)
theorem wrap_bits (x : Bits) : bits (wrap x)=true::false::x :=
  (canonical _).mpr (Or.inr ⟨_,rfl⟩)
theorem wrap_width (x : Bits) : width (wrap x)=x.length+2 := by
  rw [← bits_len,wrap_bits]; rfl
theorem wrap_ok (x : Bits) : 2≤wrap x := by
  have z := Nat.pow_pos (a:=2) (n:=x.length) (by decide)
  simp only [wrap,value,List.length_cons,Nat.pow_succ,if_true,Bool.false_eq_true,if_false]
  omega

-- 不要求 L 可判定。若 L 可判定，可据此直接实现表。
open Classical in
noncomputable def hidden (L : Bits → Prop) (a n : Nat) : Nat := n^a + if L ((bits n).drop 2) then 0 else 1

theorem hidden_growth (L : Bits → Prop) (a : Nat) :
    Lower (hidden L a) a 0 ∧ Upper (hidden L a) a 1 := by
  constructor
  · intro n _
    simp only [hidden,Nat.pow_zero,Nat.one_mul]
    omega
  intro n hn
  have := Nat.pow_pos (a:=n) (n:=a) (by omega)
  simp only [hidden,Nat.pow_one]
  split <;> omega

theorem hidden_mono (L : Bits → Prop) {a : Nat} (ha : 0<a) {m n : Nat} (h : m≤n) :
    hidden L a m≤hidden L a n := by
  rcases Nat.eq_or_lt_of_le h with e|lt
  · subst n; exact Nat.le_refl _
  have := pow_strict lt ha
  unfold hidden
  split <;> split <;> omega

def wrapQuery (a : Nat) (x : Bits) := encode binary (wrap x) (wrap x^a)
theorem hidden_reduction (L : Bits → Prop) (x : Bits) {a : Nat} (ha : 0<a) :
    (L x ↔ Gate (threshold (hidden L a)) binary (wrapQuery a x)) ∧
    (wrapQuery a x).length≤(a+1)*(x.length+2)+1 := by
  constructor
  · simp only [wrapQuery,Gate,parse_code binary _ _ (wrap_ok x),threshold,hidden,wrap_bits]
    split
    · rename_i e
      rw [wrap_bits] at e
      exact ⟨fun _ => Nat.le_refl _,fun _ => e⟩
    rename_i e
    rw [wrap_bits] at e
    exact ⟨fun h => False.elim (e h),fun h => by omega⟩
  have e := pow_strict (in_width (wrap x)) ha
  rw [← Nat.pow_mul, Nat.mul_comm (width (wrap x)) a] at e
  have w := width_le e (Nat.mul_pos ha (width_pos _))
  rw [wrap_width] at w
  rw [wrapQuery,binary_len,wrap_width,Nat.succ_mul]
  omega

-- 反例针对逐维保留最大预算的做法。两个正问改成合取后，唯一真孩子会被丢掉。
def both (q : Nat × Nat) : Prop := 1≤q.1 ∧ 1≤q.2
theorem conjunction_fails :
    both (1,1) ∧ ¬both (2,0) ∧ ¬both (0,2) ∧
    ((1,1) : Nat × Nat).1 < ((2,0) : Nat × Nat).1 ∧
    ((1,1) : Nat × Nat).2 < ((0,2) : Nat × Nat).2 := by
  simp [both]

-- 负问按最大预算筛选同样会丢掉唯一真文字。
theorem negative_fails : (¬1≤(0:Nat)) ∧ ¬(¬1≤(1:Nat)) ∧ (0:Nat)<1 := by decide
end SizeGate
#print axioms SizeGate.hidden_growth
#print axioms SizeGate.hidden_mono
#print axioms SizeGate.hidden_reduction
#print axioms SizeGate.conjunction_fails
#print axioms SizeGate.negative_fails
