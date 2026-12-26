-- SPDX-License-Identifier: MIT
-- 统一入口。三个参数依次为题型、主带编码、主带。两个证书均是裸比特串。
import GateWordCost
namespace SizeGate.Word
open Threshold Mode
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def Quantified (d : Kind) (t : Mode) (z : Tape) (L : Nat) :=
  ∀ u : Bits, u.length≤L → ∃ v : Bits, v.length≤L ∧ verify d t z u v=true

-- 允许加长两种证书的共同上界，超出实际指令预算的扰动仍视为非法。
theorem pad (d : Kind) (t : Mode) (z : Tape) {L : Nat} (e : lengthBound d t z.length≤L) :
    Gate (threshold (radius d)) t z ↔ Quantified d t z L := by
  unfold Quantified Gate verify execute
  cases p : parse t z with
  | none =>
    constructor
    · intro h; contradiction
    intro h
    obtain ⟨_,_,f⟩ := h [] (Nat.zero_le _)
    contradiction
  | some a =>
    obtain ⟨n,k⟩ := a
    have h := (input_size p).1
    have u := capacity d p
    simp only [dif_pos h]
    exact (exact_task d h).trans ((task d n h).binary_words
      (Nat.le_trans u.1 e) (Nat.le_trans u.2 e))

theorem unary_gate (d : Kind) (z : Tape) :
    let m := z.length
    let B := cap d m
    (Gate (threshold (radius d)) unary z ↔ Quantified d unary z ((m+3)*B)) ∧
    ∀ u v : Bits, (execute d unary z u v).slots≤2*B ∧
      (execute d unary z u v).calls≤2*B ∧
      work d unary z u v≤m+2+((m+3)*(2*B)+2*B+m*m*(2*B+1)) := by
  refine ⟨verified d unary z,?_⟩
  intro u v
  have h := tally d unary z u v
  exact ⟨h.1,h.2,unary_cost d z u v⟩

theorem binary_gate (d : Kind) (z : Tape) :
    let m := z.length
    (Gate (threshold (radius d)) binary z ↔ Quantified d binary z (2^(66+m*4))) ∧
    ∀ u v : Bits, work d binary z u v≤2^(69+m*5) :=
  ⟨pad d binary z (binary_lengths d _),binary_cost d z⟩

-- 小盘运行测试。按位指定两段，一并覆盖行列反向、越界和预算截断。
namespace Smoke
def slideU : Bits := [false,false,false,false]
def slideD : Bits := [false,true,false,false]
def rollR : Bits := [false,false,false,true]
def rollL : Bits := [false,true,false,true]
def downC : Bits := [true,false,false,true]
def upC : Bits := [true,true,false,true]
def input (k : Nat) := encode unary 3 k

#guard verify .slide unary (input 1) slideU slideD
#guard !verify .slide unary (input 1) slideU slideU
#guard !verify .slide unary (input 0) slideU slideD
#guard verify .slide unary (input 0) (slideU++slideD) []
#guard verify .slide unary (input 1) slideD [true]
#guard verify .slide unary (input 1) [true] [true]
#guard !verify .slide unary (input 1) slideU [true]
#guard verify .slide unary (input 1) rollR []
#guard !verify .slide unary (encode unary 1 9) [] []
#guard !verify .slide unary [] [] []
#guard verify .loop unary (input 1) rollR rollL
#guard !verify .loop unary (input 1) rollR rollR
#guard verify .loop unary (input 1) downC upC
#guard verify .loop unary (input 2) (rollR++downC) (upC++rollL)
#guard !verify .loop unary (input 2) (rollR++downC) (rollL++upC)
#guard !verify .loop unary (input 1) (rollR++downC) (upC++rollL)
#guard verify .loop unary (input 1) [false,false,true,true] []
#guard !verify .loop unary (input 1) rollR [false,false,true,true]
#guard verify .loop binary (encode binary 3 1) rollR rollL
#guard !verify .loop binary (encode binary 3 0) rollR rollL
#guard !verify .loop unary [.bit true,.bit true,.sep,.bit false,.bit true] [] []
#guard (execute .loop unary (input 2) (rollR++downC) (upC++rollL)).calls==4
#guard (execute .slide unary (input 1) slideD [true]).calls==1
#guard (execute .slide unary (input 1) slideU [true]).calls==1
#guard (execute .slide unary (input 1) slideU [true]).slots==2
end Smoke

#print axioms slides
#print axioms loops
#print axioms tight
#print axioms unary_gate
#print axioms binary_gate
end SizeGate.Word
