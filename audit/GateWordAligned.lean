-- SPDX-License-Identifier: MIT
-- 将定长二进制证书和“大预算直接接受”两种表述接到真实验证器。
-- 证书前导零仅用于定长填充，主带两字段仍按原规则严格解析。
import GateWordFinal
namespace SizeGate.Word.Aligned
open Threshold Mode
set_option maxHeartbeats 1000000

def strip : Bits → Bits
  | [] => []
  | false::x => strip x
  | true::x => x

def fill (L : Nat) (x : Bits) : Bits :=
  List.replicate (L-x.length) false ++ true::x

theorem strip_zeros (x : Bits) (k : Nat) :
    strip (List.replicate k false ++ true::x)=x := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih

theorem exact_fill {x : Bits} {L : Nat} (h : x.length≤L) :
    (fill L x).length=L+1 ∧ strip (fill L x)=x := by
  refine ⟨?_,strip_zeros _ _⟩
  simp only [fill,List.length_append,List.length_replicate,List.length_cons]
  omega

theorem strip_cost (x : Bits) : (strip x).length≤x.length := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons b x ih =>
    cases b
    · exact Nat.le_succ_of_le ih
    exact Nat.le_succ _

theorem short {x : Bits} {L : Nat} (h : x.length=L+1) :
    (strip x).length≤L := by
  cases x with
  | nil => contradiction
  | cons b x =>
    have e := Nat.succ.inj h
    cases b
    · exact Nat.le_trans (strip_cost x) (Nat.le_of_eq e)
    exact Nat.le_of_eq e

def Exact (R : Bits → Bits → Bool) (L : Nat) :=
  ∀ u : Bits, u.length=L+1 → ∃ v : Bits, v.length=L+1 ∧ R (strip u) (strip v)=true

theorem padding (R : Bits → Bits → Bool) (L : Nat) :
    (∀ u : Bits, u.length≤L → ∃ v : Bits, v.length≤L ∧ R u v=true) ↔ Exact R L := by
  constructor
  · intro e u hu
    obtain ⟨v,hv,t⟩ := e (strip u) (short hu)
    obtain ⟨eq,r⟩ := exact_fill hv
    exact ⟨fill L v,eq,by rw [r];exact t⟩
  intro e u hu
  obtain ⟨eq,r⟩ := exact_fill hu
  obtain ⟨v,hv,t⟩ := e (fill L u) eq
  rw [r] at t
  exact ⟨strip v,short hv,t⟩

-- 主带非法则拒绝。解析成功后才准用上界直接接受，避免畸形大预算串混入。
def early (d : Kind) (t : Mode) (z : Tape) : Bool :=
  match parse t z with
  | none => false
  | some (n,k) => decide (cap d n≤k)

def quick (d : Kind) (t : Mode) (z : Tape) (u v : Bits) :=
  early d t z || verify d t z u v

theorem safe {d : Kind} {t : Mode} {z : Tape} (e : early d t z=true) :
    Gate (threshold (radius d)) t z := by
  unfold early at e
  cases p : parse t z with
  | none => rw [p] at e; contradiction
  | some a =>
    obtain ⟨n,k⟩ := a
    simp only [p,decide_eq_true_eq] at e
    have h := (input_size p).1
    simp only [Gate,p,threshold]
    refine Nat.le_trans ?_ e
    cases d
    · exact (slider_spec n h).2.2
    exact (loopover_spec n h).2.2

theorem gate (d : Kind) (t : Mode) (z : Tape) {L : Nat} (wide : lengthBound d t z.length≤L) :
    Gate (threshold (radius d)) t z ↔ Exact (quick d t z) L := by
  rw [←padding]
  constructor
  · intro h u hu
    obtain ⟨v,hv,f⟩ := (pad d t z wide).mp h u hu
    exact ⟨v,hv,by simp [quick,f]⟩
  intro h
  by_cases e : early d t z=true
  · exact safe e
  apply (pad d t z wide).mpr
  intro u hu
  obtain ⟨v,hv,f⟩ := h u hu
  exact ⟨v,hv,by simpa [quick,e] using f⟩

theorem unary_exact (d : Kind) (z : Tape) :
    Gate (threshold (radius d)) unary z ↔
      Exact (quick d unary z) ((z.length+3)*cap d z.length) :=
  gate d unary z (Nat.le_refl _)

theorem binary_exact (d : Kind) (z : Tape) :
    Gate (threshold (radius d)) binary z ↔
      Exact (quick d binary z) (2^(66+z.length*4)) :=
  gate d binary z (binary_lengths d _)

#print axioms gate
#print axioms unary_exact
#print axioms binary_exact
end SizeGate.Word.Aligned
