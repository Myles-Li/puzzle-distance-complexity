-- SPDX-License-Identifier: MIT
-- 子句三个槽各携带其为真的文字，随后续复制一起搬运，无需按子句名二次查找。
import MDFTripleRight
namespace MDBudget.FromTriple
open MDFlow MDFlow.Bip MDFlow.Bip.Source DirectedTRVB
open MDBudget.Input (collect collect_time collect_val)
variable {I J : Type}

abbrev Stamped (I J : Type) := Slot I J × Token I
def stamp (F : Triple I J) (s : Slot I J) : Stamped I J := (s,value F s)
def slotLeft (x : Token I) : Stamped I J := (.inl x,x)

def slotRow (r : Row I J) : List (Stamped I J) :=
  [(.inr (r.1,.a),r.2.1),(.inr (r.1,.b),r.2.2.1),(.inr (r.1,.c),r.2.2.2)]

theorem stamp_row (F : Triple I J) (js : List J) :
    gather slotRow (js.map (row F))=
      ((cross js places.seq).map Sum.inr).map (stamp F) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,gather,ih,cross]
    rfl

def rowsB (f : Formula I J) := collect (fun r => .one (slotRow r)) f.clauses

theorem rows_ok (F : Triple I J) :
    (rowsB (encode F)).val=(((pairs F.clauses places).seq.map Sum.inr).map (stamp F)) ∧
    (rowsB (encode F)).time≤6*m F+1 := by
  have t := collect_time (fun r => .one (slotRow r)) (encode F).clauses 4
    (fun _ _ => Nat.le_refl _)
  rw [rowLen] at t
  rw [rowsB,collect_val]
  exact ⟨stamp_row F F.clauses.seq,t⟩

def slotsB (f : Formula I J) : Bill (List (Stamped I J)) :=
  catP (mapP slotLeft (tokenB f)) (rowsB f)

theorem slots_ok (F : Triple I J) :
    (slotsB (encode F)).val=(slots F).seq.map (stamp F) ∧
    (slotsB (encode F)).time≤11*n F+6*m F+8 := by
  obtain ⟨a,b⟩ := token_ok F
  obtain ⟨u,y⟩ := rows_ok F
  rw [slotsB,(catP_ok _ _).1,(catP_ok _ _).2,(mapP_ok _ _).1,(mapP_ok _ _).2,a,u,
    List.length_map,token_len]
  refine ⟨?_,by omega⟩
  change _=(((tokens F).seq.map Sum.inl)++(pairs F.clauses places).seq.map Sum.inr).map (stamp F)
  simp only [List.map_append,List.map_map]
  rfl

#print axioms slots_ok
end MDBudget.FromTriple
