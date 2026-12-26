-- SPDX-License-Identifier: MIT
-- 区分零个子句与含一个空子句。显式列出的未用变量仍参与赋值枚举。
import MDFShortBuild
namespace MDBudget.FromShort.Examples
open MDFlow MDFlow.Short MDFlow.Bip MDFlow.Bip.Source
open MDBudget.Match (strict)
open MDBudget.PriorityBoard (box known)
open DirectedTRVB
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def one : Enum Unit := ⟨[()],by intro x;cases x;simp,by simp [Apart]⟩
def zero : CNF (Fin 0) (Fin 0) :=
  ⟨finite 0,finite 0,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
def empty : CNF (Fin 0) Unit := ⟨finite 0,one,fun _ => [],fun _ => by simp⟩
def unused : CNF Bool (Fin 0) :=
  ⟨⟨[false,true],by intro x;cases x <;> simp,by simp [Apart]⟩,finite 0,
    fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
def unary : CNF Unit Unit := ⟨one,one,fun _ => [((),true)],fun _ => by simp⟩
def binary : CNF Unit Unit := ⟨one,one,fun _ => [((),false),((),true)],fun _ => by simp⟩

theorem zero_one : Card (strict (box zero.triple)) 1 := by
  have k : zero.number=1 := by decide
  exact k ▸ (totals zero).1

theorem empty_zero :
    Card (strict (box empty.triple)) 0 ∧
    Card (Match.shortest (box (Extra.add empty.triple))) 1 := by
  have k : empty.number=0 := by decide
  have h := totals empty
  rw [k] at h
  exact ⟨h.1,h.2.2.2.1⟩

theorem free_four : Card (strict (box unused.triple)) 4 := by
  have k : unused.number=4 := by decide
  exact k ▸ (totals unused).1

def brief {I J : Type} [DecidableEq I] (F : CNF I J) :=
  (F.atoms.seq.length,F.clauses.seq.length,F.number,satCount F.triple,
    (compile (encode F)).time)

#eval brief zero
#eval brief empty
#eval brief unused
#eval brief unary
#eval brief binary
#print axioms zero_one
#print axioms empty_zero
#print axioms free_four
end MDBudget.FromShort.Examples
