-- SPDX-License-Identifier: MIT
-- 原始输入样例只列整数名和文字记录。无效表一律拒绝，不把失败当成零个解。
import MDFNamedReport
namespace MDBudget.Named.Examples
open MDFlow.Input
set_option maxHeartbeats 500000
set_option maxRecDepth 6000

def zero : Form := ⟨[],[]⟩
def empty : Form := ⟨[],[[]]⟩
def free : Form := ⟨[-9,3],[]⟩
def names : Form := ⟨[-9,3,12345678901234567890123456789101],[
  [(-9,true),(-9,true),(3,true)], [(-9,false),(3,true)]]⟩
def repeated : Form := ⟨[-9,-9],[]⟩
def undeclared : Form := ⟨[1],[[(2,false)]]⟩
def tooLong : Form := ⟨[1],[[(1,false),(1,true),(1,true),(1,true)]]⟩

def inspect (s : Form) :=
  if e : (valid s).val=true then
    let h := (valid_ok s).1.mp e
    some (number s h,(source s h).number,(valid s).time,(table s h).time)
  else none

#eval inspect zero
#eval inspect empty
#eval inspect free
#eval inspect names
#eval inspect repeated
#eval inspect undeclared
#eval inspect tooLong

theorem bypass (b : Bool) :
    (issue repeated b).val=none ∧ (issue undeclared b).val=none ∧
    (issue tooLong b).val=none := by
  exact ⟨(reject repeated b (mt (valid_ok _).1.mpr (by decide))).1,
    (reject undeclared b (mt (valid_ok _).1.mpr (by decide))).1,
    (reject tooLong b (mt (valid_ok _).1.mpr (by decide))).1⟩

theorem exact_four (b : Bool) :
    ∃ p,(issue names b).val=some p ∧ (verify b p).val=true ∧
      MDFlow.Bip.Card (fun v => (witness b p v).val=true) 4 := by
  have k : number names ((valid_ok names).1.mp (by decide))=4 := by decide
  exact k ▸ (total names b).2 ((valid_ok names).1.mp (by decide))

#print axioms bypass
#print axioms exact_four
end MDBudget.Named.Examples
