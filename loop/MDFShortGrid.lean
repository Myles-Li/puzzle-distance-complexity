-- SPDX-License-Identifier: MIT
-- 对任意零至三文字子句表，逐格输出的盘和附带字可以独立核验。
import MDFShortExamples
import MDBDisplay
namespace MDBudget.FromShort
open MDFlow.Short MDFlow.Bip MDJoin MDBudget.Match Belt.Reversed PriorityBoard
set_option maxHeartbeats 400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 6500
variable {I J : Type} [DecidableEq I] [DecidableEq J] (F : CNF I J)

def showGrid (b : Bool) (t : Table I J) (ok : Valid t) :=
  (build t ok b).bind render

def span (b : Bool) (v r : Nat) :=
  if b then 3128*v+5984*r+11547 else 2176*v+952*r+3387

def bill (b : Bool) (v r : Nat) :=
  cost v r+(if b then extendedCost (v+1) (r+1) else PriorityBoard.cost (v+1) (r+1))+
    1+gridCost (span b v r)+1

theorem display (b : Bool) :
    let z := showGrid b (encode F) (valid F)
    z.val=(if b then puzzle (Extra.add F.triple) (known F.triple)
      else puzzle F.triple (spare F.triple)) ∧
    z.time≤bill b F.atoms.seq.length F.clauses.seq.length := by
  obtain ⟨x,y,u,w⟩ := output F
  dsimp only [showGrid,Bill.bind,bill]
  cases b
  · rw [x]
    have h := render_ok F.triple (spare F.triple)
    rw [(dimensions F).1] at h
    exact ⟨h.1,Nat.succ_le_succ (Nat.add_le_add y h.2)⟩
  rw [u]
  have h := render_ok (Extra.add F.triple) (known F.triple)
  rw [(dimensions F).2] at h
  exact ⟨h.1,Nat.succ_le_succ (Nat.add_le_add w h.2)⟩

theorem ordinary :
    let z := showGrid false (encode F) (valid F)
    let p := z.val
    p.n=span false F.atoms.seq.length F.clauses.seq.length ∧ p.cells.size=p.n*p.n ∧
    z.time≤bill false F.atoms.seq.length F.clauses.seq.length ∧
    (Raster.check p.n p.cells (some p.steps.length) p.steps).val=true ∧
    Card (fun v => (Raster.accept p.n p.cells none v).val=true) F.number := by
  have k := display F false
  have e : (showGrid false (encode F) (valid F)).val=puzzle F.triple (spare F.triple) := k.1
  dsimp only
  rw [e]
  dsimp only [puzzle]
  have h := Raster.accept_count (solid (box F.triple)) (packed F.triple) none
  change Card _ (Arrow.Manhattan _ _) at h
  rw [(totals F).2.1] at h
  exact ⟨(dimensions F).1,(packed F.triple).extent,k.2,
    (Raster.check_valid (solid (box F.triple)) (packed F.triple) _ _).1.mpr
      ⟨(gap F.triple).1,rfl⟩,h⟩

theorem alternate :
    let z := showGrid true (encode F) (valid F)
    let p := z.val
    p.n=span true F.atoms.seq.length F.clauses.seq.length ∧ p.cells.size=p.n*p.n ∧
    z.time≤bill true F.atoms.seq.length F.clauses.seq.length ∧
    (Raster.check p.n p.cells none p.steps).val=true ∧
    Card (fun v => (Raster.other p.n p.cells p.steps v).val=true) F.number := by
  have k := display F true
  have e : (showGrid true (encode F) (valid F)).val=
    puzzle (Extra.add F.triple) (known F.triple) := k.1
  dsimp only
  rw [e]
  dsimp only [puzzle]
  have h := (totals F).2.2
  have len := (bonus_count F.triple).2.1
  have g := solid (box (Extra.add F.triple))
  have p := packed (Extra.add F.triple)
  have a := (Raster.check_valid g p none (known F.triple)).1.mpr ⟨h.1.1,len⟩
  exact ⟨(dimensions F).2,p.extent,k.2,a,Raster.other_count g p h.1.1 len h.2.2⟩

#print axioms display
#print axioms ordinary
#print axioms alternate
end MDBudget.FromShort
