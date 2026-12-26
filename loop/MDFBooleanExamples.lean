-- SPDX-License-Identifier: MIT
-- 四种输入中只有 11 不被 NAND 接受。零门电路输出第一位，另一位不出现。
import MDFBooleanTable
namespace MDBudget.FromCircuit.Sample
open MDFlow MDFlow.Boolean MDFlow.Bip.Source DirectedTRVB

def two : Enum Bool :=
  ⟨[false,true],by intro b;cases b <;> simp,by simp [Apart]⟩

def nand : Circuit Bool 1 :=
  ⟨two,fun _ => .nand (.inl false) (.inl true),.inr 0⟩

def bare : Circuit Bool 0 := ⟨two,Fin.elim0,.inl false⟩

theorem nand_ok : nand.Ordered := by intro _;exact ⟨trivial,trivial⟩
theorem bare_ok : bare.Ordered := by intro j;exact Fin.elim0 j

theorem nand_count : satCount nand.triple=3 := by
  rw [←nand.parsimonious nand_ok]
  decide

theorem bare_count : satCount bare.triple=2 := by
  rw [←bare.parsimonious bare_ok]
  decide

#eval (nand.number,satCount nand.triple,(compile (encode nand)).time)
#eval (bare.number,satCount bare.triple,(compile (encode bare)).time)
#print axioms nand_count
#print axioms bare_count
end MDBudget.FromCircuit.Sample
