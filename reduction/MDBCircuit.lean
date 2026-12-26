-- SPDX-License-Identifier: MIT
import MDBPlus
/-!
有序 NAND 电路的每个接受输入对应一条实际方向串。未使用的输入仍作为独立见证。
-/
namespace MDBudget.PriorityBoard
open MDFlow.Bip (Card)
open MDFlow.Bip.Source (n m satCount sat_card Satisfies)
open MDFlow.Parsimonious MDFlow.Boolean
open MDGrid (expand_area four_mul predicted_bounds)
open MDJoin MDCalls Parking Belt.Reversed OptimalSearch MDBudget.Match
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4000

variable {I : Type} [DecidableEq I] {q : Nat} (D : Circuit I q) (h : D.Ordered)

theorem dimensions :
    side (box D.triple)=136*(16*D.inputs.seq.length+37*q+8)+123 ∧
    side (box (Extra.add D.triple))=136*(23*D.inputs.seq.length+155*q+61)+123 := by
  rw [fit,size,bonus_fit,D.sizes.1,D.sizes.2]
  constructor <;> omega

theorem circuit_count :
    let N := box D.triple
    Card (strict N) D.number ∧ Arrow.Manhattan (side N) (start N)=D.number ∧
    Card (fun v => (Raster.guess (side N) (Output.entries (side N) (start N)) v).val=true)
      D.number := by
  rw [D.parsimonious h]
  exact total D.triple

theorem circuit_gap :
    let N := box D.triple
    Arrow.Moves (side N) (start N) (spare D.triple) (rowGoal (side N)) ∧
    (spare D.triple).length=M N+2 ∧ (ground N ↔ ∃ x,D.accepts x=true) ∧
    (shortest N (spare D.triple) ↔ ¬∃ x,D.accepts x=true) := by
  have sat : D.triple.Sat ↔ ∃ x,D.accepts x=true :=
    ⟨fun ⟨x,a⟩ => ⟨_,(D.backward h _ a).1⟩,fun ⟨x,t⟩ => ⟨_,(D.forward h _ t).1⟩⟩
  have g := gap D.triple
  exact ⟨g.1,g.2.1,g.2.2.1.trans sat,g.2.2.2.1.trans (not_congr sat)⟩

theorem circuit_inverse :
    let N := box D.triple
    (∀ x,D.accepts x=true → strict N (emit D.triple (D.eval x)) ∧
      Circuit.read (restore D.triple (emit D.triple (D.eval x)))=x) ∧
    (∀ ds,strict N ds → D.accepts (Circuit.read (restore D.triple ds))=true ∧
      emit D.triple (D.eval (Circuit.read (restore D.triple ds)))=ds) := by
  constructor
  · intro x v
    have t := D.forward h x v
    have u := direct _ _ t.1
    refine ⟨u.1,?_⟩
    rw [u.2,t.2]
  intro ds p
  obtain ⟨a,z⟩ := inverse D.triple ds p
  obtain ⟨t,u⟩ := D.backward h _ a
  exact ⟨t,by rw [u,z]⟩

theorem circuit_more :
    let N := box (Extra.add D.triple)
    let ds := known D.triple
    shortest N ds ∧ ((∃ w,shortest N w ∧ w≠ds) ↔ ∃ z,D.accepts z=true) ∧
    Card (shortest N) (D.number+1) ∧ Arrow.Manhattan (side N) (start N)=D.number+1 := by
  have sat : D.triple.Sat ↔ ∃ x,D.accepts x=true :=
    ⟨fun ⟨x,a⟩ => ⟨_,(D.backward h _ a).1⟩,fun ⟨x,t⟩ => ⟨_,(D.forward h _ t).1⟩⟩
  have t := bonus_count D.triple
  rw [D.parsimonious h]
  exact ⟨t.1,t.2.2.1.trans sat,t.2.2.2.2⟩

theorem circuit_alternates :
    let N := box (Extra.add D.triple)
    (∀ x,D.accepts x=true → (shortest N (more D.triple (D.eval x)) ∧ more D.triple (D.eval x)≠known D.triple) ∧
      Option.map Circuit.read (original D.triple (more D.triple (D.eval x)))=some x) ∧
    (∀ ds,shortest N ds → ds≠known D.triple →
      ∃ x,D.accepts x=true ∧ Option.map Circuit.read (original D.triple ds)=some x ∧
        more D.triple (D.eval x)=ds) := by
  have k := bonus_inverse D.triple
  constructor
  · intro x p
    obtain ⟨a,e⟩ := D.forward h x p
    obtain ⟨q,u⟩ := k.1 _ a
    refine ⟨q,?_⟩
    rw [u]
    exact congrArg some e
  intro ds t ne
  obtain ⟨x,p,m,w⟩ := k.2 _ t ne
  obtain ⟨a,e⟩ := D.backward h _ p
  exact ⟨Circuit.read x,a,by rw [m];rfl,by rw [e,w]⟩

#print axioms dimensions
#print axioms circuit_count
#print axioms circuit_gap
#print axioms circuit_inverse
#print axioms circuit_more
#print axioms circuit_alternates
end MDBudget.PriorityBoard
