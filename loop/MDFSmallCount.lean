-- SPDX-License-Identifier: MIT
-- 一条边对应三条最短词。单一正变量子句检验位段提取。
import MDFFormulaCount
namespace MDFlow.Bip.Small
open DirectedTRVB Source

def single : Enum Unit := ⟨[()],by intro x;cases x;simp,by simp [Apart]⟩
def edge : Graph Unit Unit Unit := ⟨single,single,single,id,id⟩
def unitClause : Triple Unit Unit := ⟨single,single,fun _ _ => ((),true)⟩

theorem three : number edge=3 := by decide
theorem bits : satCount unitClause=1 := by decide
theorem weighted : number (graph unitClause)=262665 := by
  rw [power_sum]
  decide
theorem decode : 262665 / 8 % 8 = satCount unitClause := by rw [bits]

#eval number edge
#eval powers (base unitClause) (degree unitClause) (allBits (tokens unitClause)).seq
#print axioms three
#print axioms weighted
end MDFlow.Bip.Small
