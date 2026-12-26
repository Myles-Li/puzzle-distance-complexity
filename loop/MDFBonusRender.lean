-- SPDX-License-Identifier: MIT
-- 在附带已知严格解的盘上，分别导出保底解、指定解和由原满足赋值写出的其余解。
import MDFDraw
import MDFPriorityExamples
import MDFMoreValues
open MDFlow MDFlow.Bip MDFlow.Bip.Source MDFlow.Parsimonious.Examples
open MDBudget.Priority (bundle input taken)
namespace MDFlow.Export
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5600

@[nospecialize,noinline] def bonusCase {I J : Type} [DecidableEq I] [DecidableEq J] (k : Nat)
    (F : Triple I J) : IO Unit := do
  let a := MDBudget.FromTriple.encode F
  let g := MDBudget.Extra.add F
  let b := bundle (MDBudget.FromTriple.encode g) none
  let N := MDBudget.Source.network b.val.1 (taken g).1.safe
  rowOut 10 [k]
  draw N (m g) (n g)
  itinerary N (fun t => (MDBudget.Bill.seek t false b.val.2).val) b.val.1.trace
  let h := MDBudget.Extra.build a
  let first := bundle h.val.1 (some h.val.2)
  itinerary N (fun t => (MDBudget.Bill.seek t false first.val.2).val) first.val.1.trace
  for x in (allBits F.atoms).seq.filter (check F) do
    let labels := MDBudget.Extra.extend a (input F x)
    let u := bundle h.val.1 (some labels.val)
    itinerary N (fun t => (MDBudget.Bill.seek t false u.val.2).val) u.val.1.trace
  rowOut 9 []

def bonusSample : Nat → IO Unit
  | 0 => bonusCase 0 zero
  | 1 => bonusCase 1 unused
  | _ => throw (IO.userError "附带最短解的小例编号只能是 0 或 1")
end MDFlow.Export

def main (args : List String) : IO Unit := do
  for a in args do
    match a.toNat? with
    | some k => MDFlow.Export.bonusSample k
    | none => throw (IO.userError "小例编号必须是非负整数")
