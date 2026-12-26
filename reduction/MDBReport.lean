-- SPDX-License-Identifier: MIT
import MDBDisplay
/-!
端到端。给一张按行数表即可验证。普通实例对严格解计数保数，
指定实例排除一条已知最短解后，对剩余最短解计数保数。
-/
namespace MDBudget.PriorityBoard
open MDFlow.Boolean MDFlow.Bip MDJoin MDBudget.Match Belt.Reversed
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
variable {I : Type} [DecidableEq I] {q : Nat} (D : Circuit I q) (h : D.Ordered)

theorem grid_count :
    let y := present false (FromCircuit.encode D) (FromCircuit.valid D)
    let p := y.val
    p.n=scaleSide false D.inputs.seq.length q ∧ p.cells.size=p.n*p.n ∧
    y.time≤charge false D.inputs.seq.length q ∧
    (Raster.check p.n p.cells (some p.steps.length) p.steps).val=true ∧
    Card (fun v => (Raster.accept p.n p.cells none v).val=true) D.number := by
  have k := printed D false
  have e : (present false (FromCircuit.encode D) (FromCircuit.valid D)).val=
      puzzle D.triple (spare D.triple) := k.1
  simp only [e,puzzle]
  have w := Raster.accept_count (solid (box D.triple)) (packed D.triple) none
  change Card _ (Arrow.Manhattan (side (box D.triple)) (start (box D.triple))) at w
  rw [(circuit_count D h).2.1] at w
  exact ⟨(dimensions D).1,(packed D.triple).extent,k.2,
    (Raster.check_valid (solid (box D.triple)) (packed D.triple)
      (some (spare D.triple).length) (spare D.triple)).1.mpr ⟨(circuit_gap D h).1,rfl⟩,w⟩

theorem other_strings :
    let N := box (Extra.add D.triple)
    Card (fun ds => shortest N ds ∧ ds≠known D.triple) D.number := by
  have k := circuit_more D h
  exact Raster.remove_one k.2.2.1 k.1

theorem nonempty_iff {A : Type} {P : A → Prop} {k : Nat} (h : Card P k) :
    (∃ x,P x) ↔ 0<k := by
  obtain ⟨l,_,e,rfl⟩ := h
  constructor
  · rintro ⟨x,m⟩
    have u := (e x).mpr m
    cases l with
    | nil => contradiction
    | cons _ _ => exact Nat.succ_pos _
  intro s
  cases l with
  | nil => exact False.elim ((Nat.lt_irrefl _) s)
  | cons x l => exact ⟨x,(e x).mp (List.mem_cons_self _ _)⟩

theorem same_positive {A B : Type} {P : A → Prop} {Q : B → Prop} {k : Nat}
    (u : Card P k) (v : Card Q k) : (∃ x,P x) ↔ ∃ x,Q x :=
  (nonempty_iff u).trans (nonempty_iff v).symm

theorem grid_other :
    let y := present true (FromCircuit.encode D) (FromCircuit.valid D)
    let p := y.val
    p.n=scaleSide true D.inputs.seq.length q ∧ p.cells.size=p.n*p.n ∧
    y.time≤charge true D.inputs.seq.length q ∧
    (Raster.check p.n p.cells none p.steps).val=true ∧
    Card (fun v => (Raster.other p.n p.cells p.steps v).val=true) D.number ∧
    ((∃ v,(Raster.other p.n p.cells p.steps v).val=true) ↔ ∃ x,D.accepts x=true) := by
  have k := printed D true
  have e : (present true (FromCircuit.encode D) (FromCircuit.valid D)).val=
      puzzle (Extra.add D.triple) (known D.triple) := k.1
  simp only [e,puzzle]
  have s := circuit_more D h
  have m := (bonus_count D.triple).2.1
  have g := solid (box (Extra.add D.triple))
  have p := packed (Extra.add D.triple)
  have good := (Raster.check_valid g p none (known D.triple)).1.mpr ⟨s.1.1,m⟩
  have u := Raster.other_count g p s.1.1 m s.2.2.2
  exact ⟨(dimensions D).2,p.extent,k.2,good,u,same_positive u D.card⟩

#print axioms grid_count
#print axioms other_strings
#print axioms grid_other
end MDBudget.PriorityBoard
