-- SPDX-License-Identifier: MIT
-- 具体的直线布尔电路。常量门、输入门和二输入 NAND 门足以表示任意布尔电路。
-- 门的输入引用此前的线路，按最近门起算。缺省输入固定为假。
import SizeCodec
set_option maxHeartbeats 550000
set_option maxRecDepth 4096
namespace SizeGate
open Threshold

inductive Op where
  | lit (b : Bool)
  | inp (i : Nat)
  | nand (i j : Nat)
structure Circuit where
  vars : Nat
  ops : List Op

def lookupB (x : Bits) (i : Nat) := (x.get? i).getD false
def evalOp (input prev : Bits) : Op → Bool
  | .lit b => b
  | .inp i => lookupB input i
  | .nand i j => !(lookupB prev i && lookupB prev j)
def readOps (input : Bits) : List Op → Bits → Bool
  | [], prev => lookupB prev 0
  | o::os,prev => readOps input os (evalOp input prev o::prev)
def test (C : Circuit) (input : Bits) := readOps input C.ops []
def SAT (C : Circuit) := ∃ w : Bits, w.length=C.vars ∧ test C w=true

-- 取一元线路地址的显式长度。对二进制地址，编号后也只有多项式差。
def opLength : Op → Nat
  | .lit _ => 2
  | .inp i => i+2
  | .nand i j => i+j+3
def opsLength : List Op → Nat
  | [] => 0
  | o::ops => opLength o+opsLength ops
def size (C : Circuit) := C.vars+1+opsLength C.ops

def restrictOp (x : Bits) : Op → Op
  | .lit b => .lit b
  | .inp i => if i<x.length then .lit (lookupB x i) else .inp (i-x.length)
  | .nand i j => .nand i j
def restrict (C : Circuit) (x : Bits) : Circuit :=
  ⟨C.vars-x.length,C.ops.map (restrictOp x)⟩

theorem eval_restrict_op (x y prev : Bits) (o : Op) :
    evalOp y prev (restrictOp x o)=evalOp (x++y) prev o := by
  cases o with
  | lit => rfl
  | nand => rfl
  | inp i =>
    simp only [restrictOp]; split
    · rename_i h; simp only [evalOp,lookupB,List.get?_append h]
    rename_i h
    simp only [evalOp,lookupB,List.get?_append_right (show x.length≤i by omega)]

theorem read_restrict (x y prev : Bits) (ops : List Op) :
    readOps y (ops.map (restrictOp x)) prev=readOps (x++y) ops prev := by
  induction ops generalizing prev with
  | nil => rfl
  | cons o os ih => simp only [List.map_cons,readOps,eval_restrict_op,ih]

theorem restrict_ok (C : Circuit) (x : Bits) (h : x.length≤C.vars) :
    feasible C.vars (test C) x ↔ SAT (restrict C x) := by
  unfold feasible SAT
  have e (y : Bits) : test (restrict C x) y=test C (x++y) := read_restrict x y [] C.ops
  constructor
  · rintro ⟨y,h1,h2⟩
    exact ⟨y,by simp only [restrict]; omega,by rw [e]; exact h2⟩
  rintro ⟨y,h1,h2⟩
  simp only [restrict] at h1
  exact ⟨y,by omega,by rw [← e]; exact h2⟩

theorem length_restrict_op (x : Bits) (o : Op) : opLength (restrictOp x o)≤opLength o := by
  cases o with
  | lit => exact Nat.le_refl _
  | nand => exact Nat.le_refl _
  | inp i => simp only [restrictOp]; split <;> simp only [opLength] <;> omega

theorem length_restrict (x : Bits) (ops : List Op) :
    opsLength (ops.map (restrictOp x))≤opsLength ops := by
  induction ops with
  | nil => exact Nat.le_refl _
  | cons o os ih => exact Nat.add_le_add (length_restrict_op x o) ih
theorem size_restrict (C : Circuit) (x : Bits) : size (restrict C x)≤size C := by
  have h := length_restrict x C.ops
  unfold size restrict; simp only; omega
theorem vars_le (C : Circuit) : C.vars≤size C := by unfold size; omega
theorem ops_le (ops : List Op) : ops.length≤opsLength ops := by
  induction ops with
  | nil => exact Nat.le_refl _
  | cons o os ih =>
    rw [List.length_cons,opsLength]
    cases o <;> simp only [opLength] <;> omega

-- 在保留的完整赋值中直接验叶并输出见证。没有调用尺寸阈值判定。
def takeWitness (C : Circuit) : List Bits → Option Bits
  | [] => none
  | x::xs => if test C x then some x else takeWitness C xs
theorem takeWitness_sound (C : Circuit) (L : List Bits) (w : Bits)
    (h : takeWitness C L=some w) : w∈L ∧ test C w=true := by
  induction L with
  | nil => contradiction
  | cons x xs ih =>
    rw [takeWitness] at h; split at h
    · rename_i g; cases h; exact ⟨by simp,g⟩
    obtain ⟨m,g⟩ := ih h
    exact ⟨List.mem_cons.mpr (.inr m),g⟩
theorem takeWitness_exists (C : Circuit) (L : List Bits) :
    (∃ w, takeWitness C L=some w) ↔ L.any (test C)=true := by
  induction L with
  | nil => simp [takeWitness]
  | cons x xs ih =>
    cases e : test C x <;> simp [takeWitness,e,ih]

end SizeGate
#print axioms SizeGate.restrict_ok
#print axioms SizeGate.size_restrict
#print axioms SizeGate.takeWitness_exists
