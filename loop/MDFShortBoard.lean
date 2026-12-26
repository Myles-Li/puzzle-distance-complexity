-- SPDX-License-Identifier: MIT
-- 从任意短句表直达实盘。有额外已知最短字时，恢复其余每一条方向串。
import MDFShortTable
import MDBGiven
namespace MDBudget.FromShort
open MDFlow.Short
open MDFlow.Bip (Card)
open MDBudget.Match MDJoin PriorityBoard
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000
variable {I J : Type} [DecidableEq I] [DecidableEq J] (F : CNF I J)

def run (x : I → Bool) := emit F.triple (adjoin x)
def undo (ds : List Arrow.Dir) := MDFlow.Short.read (restore F.triple ds)
def more (x : I → Bool) := PriorityBoard.more F.triple (adjoin x)
def extract (ds : List Arrow.Dir) := Option.map MDFlow.Short.read (original F.triple ds)

theorem inverse :
    let N := box F.triple
    (∀ x,F.Satisfied x → strict N (run F x) ∧ undo F (run F x)=x) ∧
    (∀ ds,strict N ds → F.Satisfied (undo F ds) ∧ run F (undo F ds)=ds) := by
  constructor
  · intro x h
    have a := F.forward x h
    have b := direct F.triple _ a.1
    refine ⟨b.1,?_⟩
    rw [undo,run,b.2,a.2]
  · intro ds h
    have a := PriorityBoard.inverse F.triple ds h
    have b := F.backward _ a.1
    refine ⟨b.1,?_⟩
    rw [run,undo,b.2,a.2]

theorem other :
    let N := box (Extra.add F.triple)
    (∀ x,F.Satisfied x → (shortest N (more F x) ∧ more F x≠known F.triple) ∧
      extract F (more F x)=some x) ∧
    (∀ ds,shortest N ds → ds≠known F.triple →
      ∃ x,F.Satisfied x ∧ extract F ds=some x ∧ more F x=ds) := by
  have z := bonus_inverse F.triple
  constructor
  · intro x h
    have a := F.forward x h
    have b := z.1 _ a.1
    refine ⟨b.1,?_⟩
    rw [extract,more,b.2]
    exact congrArg some a.2
  · intro ds p d
    obtain ⟨w,h,a,b⟩ := z.2 ds p d
    have e := F.backward _ h
    refine ⟨_,e.1,?_,?_⟩
    · rw [extract,a,Option.map]
    rw [more,e.2,b]

theorem totals :
    let A := box F.triple
    let B := box (Extra.add F.triple)
    Card (strict A) F.number ∧ Arrow.Manhattan (side A) (start A)=F.number ∧
    shortest B (known F.triple) ∧ Card (shortest B) (F.number+1) ∧
    Arrow.Manhattan (side B) (start B)=F.number+1 := by
  rw [F.parsimonious]
  have a := total F.triple
  have b := bonus_count F.triple
  exact ⟨a.1,a.2.1,b.1,b.2.2.2.2⟩

theorem dimensions :
    let v := F.atoms.seq.length
    let m := F.clauses.seq.length
    side (box F.triple)=2176*v+952*m+3387 ∧
    side (box (Extra.add F.triple))=3128*v+5984*m+11547 := by
  rw [fit,size,bonus_fit,F.sizes.1,F.sizes.2]
  constructor <;> omega

#print axioms inverse
#print axioms other
#print axioms totals
#print axioms dimensions
end MDBudget.FromShort
