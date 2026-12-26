-- SPDX-License-Identifier: MIT
-- 直接从原始子句得到按顺序写出的表，用已生成的线段重算费用。
import MDTableSlots
import MDRawGrid
namespace MDGrid.Tables
open MDFlow.Input OptimalSearch

def report (cs : Raw) :=
  let N := net cs
  let b := build N
  let x := b.val.xs.length
  let f := total (b.val.legs.map (fun p => p.2.2.2.1.length+1))
  let m := f+8*N.taps.seq.length+4*N.clocks.seq.length+8*x+2
  (side N, b.val.via.length,x,b.val.legs.length,f,m,b.time)

#eval report []
#eval report [[]]
#eval report [[(-5,true)]]
end MDGrid.Tables
