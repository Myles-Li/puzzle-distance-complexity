-- SPDX-License-Identifier: MIT
-- 一个真实盘的最短方向串数中，一段连续二进制位精确给出三元公式解数。
import MDFFormulaCount
import MDVBISCount
namespace MDFlow.Bip.Source
open MDJoin MDCalls.BIS
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2000
variable {I J : Type} [DecidableEq I] [DecidableEq J] (F : Triple I J)

-- 右侧只用最终真实盘面、固定目标和对合法方向串的逐步检验。
def oracle := Arrow.Manhattan (side (graph F)) (start (graph F))

def order := 136*(2*n F+δ F*(2*n F+(n F+1)*(n F+m F))+1+
    δ F*(2*n F+(n F+1)*(2*n F+3*m F)))+123

theorem side_formula : side (graph F)=order F := by
  obtain ⟨u,v,w⟩ := sizes F
  rw [fit,u,v,w]
  rfl

theorem exact_words : Card (Shortest (graph F)) (oracle F) := by
  rw [oracle,counted]
  exact card _

theorem bit_slice :
    satCount F=(oracle F / (2^((2*n F+1)*n F))) % (2^(2*n F+1)) := by
  rw [oracle,counted,bit_value]

theorem from_count (z : Nat) (q : Card (Shortest (graph F)) z) :
    satCount F=(z / (2^((2*n F+1)*n F))) % (2^(2*n F+1)) := by
  rw [q.unique (exact_words F)]
  exact bit_slice F

theorem one_query :
    side (graph F)=order F ∧
    Shortest (graph F) (directions (graph F) empty) ∧
    Card (Shortest (graph F)) (oracle F) ∧
    satCount F=(oracle F / (2^((2*n F+1)*n F))) % (2^(2*n F+1)) :=
  ⟨side_formula F,MDCalls.BIS.known _,exact_words F,bit_slice F⟩

#print axioms side_formula
#print axioms exact_words
#print axioms from_count
#print axioms one_query
end MDFlow.Bip.Source
