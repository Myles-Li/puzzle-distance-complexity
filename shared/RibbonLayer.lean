-- SPDX-License-Identifier: MIT
-- 相邻带交换的外部路径。件的方向一律由上到下，匹配弧方向由 lane 单独决定。
import RibbonBend
import RibbonCoords
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
namespace RibbonLayout
open TileCharge Path Bend

def seam (i j : Nat) (k : Fin 4) : Cell := (centerX j + offset k, layerY i)
inductive Leg where
  | idle (j : Nat)
  | enterA
  | leaveA
  | enterB
  | leaveB
  deriving DecidableEq

namespace Leg
variable {c i j m : Nat} {k l : Fin 4} {s t : Leg} {p : Cell}

def input (c j : Nat) : Leg :=
  if j=c then .enterA else if j=c+1 then .enterB else .idle j
def output (c j : Nat) : Leg :=
  if j=c then .leaveB else if j=c+1 then .leaveA else .idle j

def enabled (c : Nat) : Leg → Prop
  | .idle j => j≠c ∧ j≠c+1
  | _ => True
def fits (m : Nat) : Leg → Prop
  | .idle j => j<m
  | _ => True

def src (i c : Nat) (k : Fin 4) : Leg → Cell
  | .idle j => seam i j k
  | .enterA => seam i c k
  | .enterB => seam i (c+1) k
  | .leaveA => south i c k
  | .leaveB => west i c k

def dst (i c : Nat) (k : Fin 4) : Leg → Cell
  | .idle j => seam (i+1) j k
  | .enterA => north i c k
  | .enterB => eastPort i c k
  | .leaveA => seam (i+1) (c+1) k
  | .leaveB => seam (i+1) c k

def piece (i c : Nat) (k : Fin 4) : Leg → Path
  | .idle j => down (centerX j+offset k) (layerY i) (layerY (i+1))
  | .enterA => dog (centerX c+offset k) ((center i c).1+offset k)
      (layerY i) (layerY i+100-offset k) ((center i c).2-30)
  | .leaveA => dog ((center i c).1+offset k) (centerX (c+1)+offset k)
      ((center i c).2+30) (layerY i+300-offset k) (layerY (i+1))
  | .enterB => into ((center i c).1+30) (centerX (c+1)+offset k)
      (layerY i) ((center i c).2+offset k)
  | .leaveB => away (centerX c+offset k) ((center i c).1-30)
      ((center i c).2+offset k) (layerY (i+1))

def shape (i c : Nat) (k : Fin 4) : Leg → Cell → Prop
  | .idle j => fun p => p.1=centerX j+offset k ∧ layerY i≤p.2 ∧ p.2≤layerY (i+1)
  | .enterA => dogSet (centerX c+offset k) ((center i c).1+offset k)
      (layerY i) (layerY i+100-offset k) ((center i c).2-30)
  | .leaveA => dogSet ((center i c).1+offset k) (centerX (c+1)+offset k)
      ((center i c).2+30) (layerY i+300-offset k) (layerY (i+1))
  | .enterB => intoSet ((center i c).1+30) (centerX (c+1)+offset k)
      (layerY i) ((center i c).2+offset k)
  | .leaveB => awaySet (centerX c+offset k) ((center i c).1-30)
      ((center i c).2+offset k) (layerY (i+1))

theorem trace (i c : Nat) (k : Fin 4) (s : Leg) :
    Trace (piece i c k s) (src i c k s) (dst i c k s) (shape i c k s) := by
  have h := offset_bound k
  cases s
  · exact Trace.downTrace _ (by unfold layerY H; omega)
  · apply dog_ok <;> (try simp only [center]) <;> omega
  · apply dog_ok <;> simp only [center,centerX,layerY,H] <;> omega
  · apply into_ok <;> simp only [center,centerX] <;> omega
  · apply away_ok <;> simp only [center,centerX,layerY,H] <;> omega

theorem simple (i c : Nat) (k : Fin 4) (s : Leg) : (piece i c k s).Simple :=
  (trace i c k s).simple
@[simp] theorem start (i c : Nat) (k : Fin 4) (s : Leg) : (piece i c k s).start=src i c k s :=
  (trace i c k s).start
@[simp] theorem finish (i c : Nat) (k : Fin 4) (s : Leg) : (piece i c k s).finish=dst i c k s :=
  (trace i c k s).finish
theorem has : (piece i c k s).Has p ↔ shape i c k s p :=
  (trace i c k s).has _

theorem input_enabled (c j : Nat) : (input c j).enabled c := by
  by_cases a : j=c <;> by_cases b : j=c+1 <;> simp [input,a,b,show c+1≠c by omega,enabled]
theorem output_enabled (c j : Nat) : (output c j).enabled c := by
  by_cases a : j=c <;> by_cases b : j=c+1 <;> simp [output,a,b,show c+1≠c by omega,enabled]
@[simp] theorem src_input (i c j : Nat) (k : Fin 4) : src i c k (input c j)=seam i j k := by
  by_cases a : j=c <;> by_cases b : j=c+1 <;> simp [input,a,b,show c+1≠c by omega,src]
@[simp] theorem dst_output (i c j : Nat) (k : Fin 4) : dst i c k (output c j)=seam (i+1) j k := by
  by_cases a : j=c <;> by_cases b : j=c+1 <;> simp [output,a,b,show c+1≠c by omega,dst]
end Leg
end RibbonLayout
