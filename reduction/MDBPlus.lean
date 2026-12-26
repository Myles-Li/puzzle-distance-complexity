-- SPDX-License-Identifier: MIT
import MDBPlusSize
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


theorem bonus_count :
    let N := box (Extra.add F)
    shortest N (known F) ∧ (known F).length=M N ∧
    ((∃ ds,shortest N ds ∧ ds≠known F) ↔ F.Sat) ∧
    ((∀ ds,shortest N ds → ds=known F) ↔ ¬F.Sat) ∧
    Card (shortest N) (satCount F+1) ∧ Arrow.Manhattan (side N) (start N)=satCount F+1 := by
  have r := law (Extra.add F)
  have y := (r.added F).send (a:=none) trivial
  have k := r.alternate F
  exact ⟨k.1,y.1.2,k.2.1,r.unique_sat F,k.2.2⟩

theorem bonus_inverse :
    let N := box (Extra.add F)
    (∀ x,Satisfies F x → (shortest N (more F x) ∧ more F x≠known F) ∧
      original F (more F x)=some x) ∧
    (∀ ds,shortest N ds → ds≠known F →
      ∃ x,Satisfies F x ∧ original F ds=some x ∧ more F x=ds) := by
  have k := ((law (Extra.add F)).added F).remainder
  simpa only [original,more,known,restore,emit,box,Function.comp_apply] using k

#print axioms one_to_one
#print axioms area
#print axioms total
#print axioms gap
#print axioms bonus_count
#print axioms bonus_inverse
end MDBudget.PriorityBoard
