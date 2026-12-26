-- SPDX-License-Identifier: MIT
-- 优先次序实表和逐格接线直接导出。候选严格解逐个枚举源公式的满足赋值。
import MDFDraw
import MDFPriorityExamples
open MDFlow MDFlow.Bip MDFlow.Bip.Source MDFlow.Parsimonious.Examples
open MDBudget.Priority (bundle input taken)
namespace MDFlow.Export
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4000

def writeCase {I J : Type} [DecidableEq I] [DecidableEq J] (k : Nat)
    (F : Triple I J) : IO Unit := do
  let a := MDBudget.FromTriple.encode F
  let b := bundle a none
  let N := MDBudget.Source.network b.val.1 (taken F).1.safe
  rowOut 10 [k]
  draw N (m F) (n F)
  itinerary N (fun t => (MDBudget.Bill.seek t false b.val.2).val) b.val.1.trace
  for x in (allBits F.atoms).seq.filter (check F) do
    let u := bundle a (some (input F x))
    itinerary N (fun t => (MDBudget.Bill.seek t false u.val.2).val) u.val.1.trace
  rowOut 9 []

def prioritySample : Nat → IO Unit
  | 0 => writeCase 0 zero
  | 1 => writeCase 1 unused
  | 2 => writeCase 2 repeated
  | 3 => writeCase 3 impossible
  | 4 => writeCase 4 tautology
  | 5 => writeCase 5 either
  | _ => throw (IO.userError "小例编号应介于零与五之间")
end MDFlow.Export

def main (args : List String) : IO Unit := do
  for a in args do
    match a.toNat? with
    | some k => MDFlow.Export.prioritySample k
    | none => throw (IO.userError "小例编号必须是非负整数")
