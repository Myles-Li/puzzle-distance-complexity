-- SPDX-License-Identifier: MIT
-- 原始判断归约的标准盘回放小例。
import MDFDraw
open MDGrid MDVisit MDFlow
namespace MDFlow.Export

def exampleOut (k : Nat) (cs : Input.Raw) (vs : List (Int → Bool)) : IO Unit := do
  rowOut 10 [k]
  draw (Input.net cs) cs.length cs.join.length
  itinerary (Input.net cs) (Input.modes cs) (Input.trace cs)
  for v in vs do
    if Input.accept cs v then itinerary (Input.net cs) (Input.controls cs v) (Input.run cs v)
    else throw (IO.userError "给出的验证赋值不满足原公式")
  rowOut 9 []

def sample : Nat → IO Unit
  | 0 => exampleOut 0 [] [fun _ => true]
  | 1 => exampleOut 1 [[]] []
  | 2 => exampleOut 2 [[(1,true)]] [fun _ => true]
  | 3 => exampleOut 3 [[(1,true)],[(1,false)]] []
  | 4 => exampleOut 4 [[(-8,true),(-8,false)]] [fun _ => true,fun _ => false]
  | _ => throw (IO.userError "小例编号应介于零与四之间")
end MDFlow.Export

def main (args : List String) : IO Unit := do
  for a in args do
    match a.toNat? with
    | some k => MDFlow.Export.sample k
    | none => throw (IO.userError "小例编号必须是非负整数")
