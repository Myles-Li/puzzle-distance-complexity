-- SPDX-License-Identifier: MIT
-- 判定与计数边界小例。严格解直接按真实盘上的方向串定义。
import MDFPriorityLaw
import MDFPriorityBudget
namespace MDFlow.Parsimonious.Examples
open DirectedTRVB Bip.Source
open MDBudget.Match (strict)
set_option synthInstance.maxSize 4000
set_option maxRecDepth 7000
set_option maxHeartbeats 4000000

def bools : Enum Bool := ⟨[false,true],by intro x;cases x <;> simp,by simp [Apart]⟩
def one : Enum Unit := ⟨[()],by intro x;cases x;simp,by simp [Apart]⟩
def noneE : Enum (Fin 0) := finite 0

-- 空公式有唯一空赋值。加入未出现的显式变量后，赋值数翻倍。
def zero : Triple (Fin 0) (Fin 0) := ⟨noneE,noneE,fun j => Fin.elim0 j⟩
def unused : Triple Unit (Fin 0) := ⟨one,noneE,fun j => Fin.elim0 j⟩
def repeated : Triple Unit Unit := ⟨one,one,fun _ _ => ((),true)⟩
def impossible : Triple Unit Bool := ⟨one,bools,fun b _ => ((),b)⟩
def tautology : Triple Unit Unit := ⟨one,one,fun _ p => ((),decide (p=.a))⟩
def either : Triple Bool Unit := ⟨bools,one,fun _ p => (decide (p=.c),true)⟩

theorem counted {I J : Type} [DecidableEq I] [DecidableEq J] (F : Triple I J) :
    Bip.Card (strict (Priority.net F.schema)) (satCount F) :=
  (law F).count (sat_card F)

theorem empty_count : Bip.Card (strict (Priority.net zero.schema)) 1 := by
  have k : satCount zero=1 := by decide
  exact k ▸ counted zero

theorem unused_count : Bip.Card (strict (Priority.net unused.schema)) 2 := by
  have k : satCount unused=2 := by decide
  exact k ▸ counted unused

theorem repeated_count : Bip.Card (strict (Priority.net repeated.schema)) 1 := by
  have k : satCount repeated=1 := by decide
  exact k ▸ counted repeated

theorem impossible_count : Bip.Card (strict (Priority.net impossible.schema)) 0 := by
  have k : satCount impossible=0 := by decide
  exact k ▸ counted impossible

theorem tautology_count : Bip.Card (strict (Priority.net tautology.schema)) 2 := by
  have k : satCount tautology=2 := by decide
  exact k ▸ counted tautology

theorem either_count : Bip.Card (strict (Priority.net either.schema)) 3 := by
  have k : satCount either=3 := by decide
  exact k ▸ counted either

def brief {I J : Type} [DecidableEq I] [DecidableEq J] (F : Triple I J) :=
  let b := MDBudget.Priority.bundle (MDBudget.FromTriple.encode F)
    (some (MDBudget.Priority.input F (fun _ => true)))
  let d := b.val.1
  (satCount F,d.taps.length,d.clocks.length,d.wire.length,d.trace.length,b.time,
    MDBudget.Priority.cap (n F) (m F))

#eval brief zero
#eval brief unused
#eval brief repeated
#eval brief impossible
#eval brief tautology
#eval brief either
#print axioms empty_count
#print axioms unused_count
#print axioms repeated_count
#print axioms impossible_count
#print axioms tautology_count
#print axioms either_count
end MDFlow.Parsimonious.Examples
