-- SPDX-License-Identifier: MIT
import MDBVia
/-!
对有序 NAND 电路的固定边查询。只收盘面，实测一条预定无向边是否出现。
问“有无经过横边的最短路”与“是否每条最短路都经过竖边”互补。
-/
namespace MDBudget.Passage
open MDFlow.Boolean MDJoin MDVisit
open MDFlow.Bip (Card)
open MDBudget.PriorityBoard MDBudget.Match
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5600
variable {I : Type} [DecidableEq I] {q : Nat} (D : Circuit I q) (h : D.Ordered)

theorem circuit_count :
    Card (tagged D.triple true) D.number := by
  rw [D.parsimonious h]
  exact count D.triple

theorem horizontal :
    (∃ ds,tagged D.triple true ds) ↔ ∃ x,D.accepts x=true :=
  same_positive (circuit_count D h) D.card

theorem vertical :
    let N := box (Extra.add D.triple)
    (∀ ds,shortest N ds → uses (side N) false ds) ↔ ¬∃ x,D.accepts x=true := by
  rw [←horizontal D h]
  constructor
  · rintro a ⟨ds,t,e⟩
    obtain ⟨u,v⟩ := locate D.triple ds t
    exact (v.mp e) (u.mp (a ds t))
  intro a ds t
  have c := locate D.triple ds t
  exact c.1.mpr (Classical.byContradiction (fun bad => a ⟨ds,t,c.2.mpr bad⟩))

theorem delivered :
    let y := present true (FromCircuit.encode D) (FromCircuit.valid D)
    let p := y.val
    y.time≤charge true D.inputs.seq.length q ∧
    (Raster.check p.n p.cells none p.steps).val=true ∧
    uses p.n false p.steps ∧ ¬uses p.n true p.steps ∧
    Card (fun v => (accepts p.n p.cells false v).val=true) 1 ∧
    Card (fun v => (accepts p.n p.cells true v).val=true) D.number := by
  have k := printed D true
  have e : (present true (FromCircuit.encode D) (FromCircuit.valid D)).val=
      puzzle (Extra.add D.triple) (known D.triple) := k.1
  have good := (grid_other D h).2.2.2.1
  simp only [e,puzzle] at good ⊢
  have t := locate D.triple _ (circuit_more D h).1
  exact ⟨k.2,good,t.1.mpr rfl,fun x => (t.2.mp x) rfl,
    counted D.triple (single _),counted D.triple (circuit_count D h)⟩

#print axioms horizontal
#print axioms vertical
#print axioms delivered
end MDBudget.Passage
