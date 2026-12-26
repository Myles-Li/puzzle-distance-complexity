-- SPDX-License-Identifier: MIT
-- 展开三次界，随附小例实测。识别任意格式的外层编码不在此计量内。
import MDFBudget
import MDFExamples
namespace MDBudget.Input
open MDFlow.Input

theorem expanded (m : Nat) : cap m = 11740*(m*(m*m))+28987*(m*m)+20588*m+4522 := by
  simp only [cap,traceCost,wireCost,tableCost,codeCost,codeLen,enumCost,square,
    Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  have h (k a : Nat) : m*(k*a)=k*(m*a) := Nat.mul_left_comm _ _ _
  simp only [Nat.mul_comm m 10,h]
  omega

theorem cubic {cs : Raw} (h : Three cs) :
    (build cs).time ≤ 11740*(cs.length*(cs.length*cs.length))+
       28987*(cs.length*cs.length)+20588*cs.length+4522 := by
  rw [←expanded]
  exact polynomial h

-- 逐例输出调用门数、时序门数、线数、保底字长、实付记录数、上界。
def report (cs : Raw) :=
  let a := build cs
  (a.val.taps.length,a.val.clocks.length,a.val.wire.length,a.val.trace.length,a.time,cap cs.length)

#eval report []
#eval report [[]]
#eval report [[(1,true)],[(1,false)]]
#eval report Examples.sample
#print axioms cubic
end MDBudget.Input
