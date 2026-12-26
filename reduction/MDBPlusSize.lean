-- SPDX-License-Identifier: MIT
import MDBPriority
/-!
附带已知最短解时，对应源赋值的是其余方向串。
-/
namespace MDBudget.PriorityBoard
open MDFlow.Bip (Card)
open MDFlow.Bip.Source (n m satCount sat_card Satisfies)
open MDFlow.Parsimonious MDFlow.Boolean
open MDGrid (expand_area four_mul predicted_bounds)
open MDJoin MDCalls Parking Belt.Reversed OptimalSearch MDBudget.Match
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4000
variable {I J : Type} [DecidableEq I] [DecidableEq J] (F : MDFlow.Triple I J)


def known := emit (Extra.add F) (Extra.encode F none)
def more (x : I → Bool) := emit (Extra.add F) (Extra.encode F (some x))
def original (ds : List Arrow.Dir) := Extra.decode (restore (Extra.add F) ds)

theorem bonus_fit : side (box (Extra.add F))=136*(23*n F+44*m F+17)+123 := by
  rw [fit,size,(Extra.sizes F).1,(Extra.sizes F).2]
  omega

#print axioms bonus_fit
end MDBudget.PriorityBoard
