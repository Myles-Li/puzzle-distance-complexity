-- SPDX-License-Identifier: MIT
-- 可读表的语义。所有表的键列都是经过证明的无重完备枚举。
import MDBudget
import MDBlockOrder
import MDCallGrid
import MDFEnums
namespace MDGrid.Tables
open MDScene DirectedTRVB
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

abbrev Leg := WidePin N × Spot × Spot × List Spot × WidePin N
abbrev Via := Pin T C × List (Crossing N × Bool)
abbrev Mount := MDCalls.Node T C (Crossing N) × MDVisit.Mount

structure Data where
  xs : List (Crossing N)
  legs : List (Leg N)
  via : List (Via N)
  mounts : List (Mount N)

def leg (i : WidePin N) : Leg N :=
  (i, (layout N).inp i, (layout N).outp i, (layout N).mid i, (split N).next i)

def nodes := MDFlow.union N.taps (MDFlow.union N.clocks (crossings N))

def spec : Data N where
  xs := (crossings N).seq
  legs := (departures N).seq.map (leg N)
  via := (pins N).seq.map (fun i => (i, (split N).via i))
  mounts := (nodes N).seq.map (fun i => (i, MDCalls.fixtures N i))

end MDGrid.Tables
