-- SPDX-License-Identifier: MIT
-- 输入为两张显表和一个输出端。每一门只生成三条记录，形成线性费用的三槽公式。
import MDFParsimonious
import MDFTripleBudget
namespace MDBudget.FromCircuit
open MDFlow MDFlow.Boolean MDFlow.Bip MDFlow.Bip.Source DirectedTRVB
open MDBudget.Input (collect collect_val collect_time unionB union_ok)
open MDBudget.FromTriple (mapP mapP_ok cross)
variable {I : Type} {q : Nat}

abbrev Entry (I : Type) (q : Nat) := Fin q × Rule I q
abbrev Constraint (I : Type) (q : Nat) := FromTriple.Row (Signal I q) (Row q)

structure Table (I : Type) (q : Nat) where
  inputs : List I
  gates : List (Entry I q)
  target : Signal I q

def item (C : Circuit I q) (j : Fin q) : Entry I q := (j,C.gates j)
def encode (C : Circuit I q) : Table I q :=
  ⟨C.inputs.seq,(finite q).seq.map (item C),C.target⟩

def symbols (t : Table I q) := unionB (.one t.inputs) (mapP Prod.fst (.one t.gates))

theorem gates_len (C : Circuit I q) : (encode C).gates.length=q := by
  rw [encode]
  dsimp only
  rw [List.length_map,finite_size]

theorem symbols_ok (C : Circuit I q) :
    (symbols (encode C)).val=C.triple.atoms.seq ∧
    (symbols (encode C)).time=3*C.inputs.seq.length+4*q+8 := by
  obtain ⟨a,b⟩ := mapP_ok Prod.fst (.one (encode C).gates)
  have u : (mapP Prod.fst (.one (encode C).gates)).val=(finite q).seq := by
    rw [a]
    simp [Bill.one,encode,item,List.map_map,Function.comp_def]
  obtain ⟨x,y⟩ := union_ok (.one (encode C).inputs) _ C.inputs (finite q) rfl u
  rw [symbols,y,b,finite_size]
  dsimp only [Bill.one]
  rw [gates_len]
  exact ⟨x,by omega⟩

def row (g : Entry I q) (p : Place) : Constraint I q :=
  (some (g.1,p),clause g.1 g.2 p .a,clause g.1 g.2 p .b,clause g.1 g.2 p .c)

def three (g : Entry I q) : List (Constraint I q) := [row g .a,row g .b,row g .c]

def demand (z : Signal I q) : Constraint I q := (none,(z,true),(z,true),(z,true))

theorem rows_eq (C : Circuit I q) (js : List (Fin q)) :
    gather three (js.map (item C))=
      ((cross js places.seq).map some).map (FromTriple.row C.triple) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,gather,ih,cross]
    rfl

def compile (t : Table I q) : Bill (FromTriple.Formula (Signal I q) (Row q)) :=
  let a := symbols t
  let b := collect (fun g => .one (three g)) t.gates
  ⟨⟨a.val,demand t.target::b.val⟩,a.time+b.time+1⟩

def cap (v q : Nat) := 3*v+10*q+10

theorem compile_ok (C : Circuit I q) :
    (compile (encode C)).val=FromTriple.encode C.triple ∧
    (compile (encode C)).time≤cap C.inputs.seq.length q := by
  obtain ⟨a,b⟩ := symbols_ok C
  have x := collect_time (fun g => .one (three g)) (encode C).gates 4
    (fun _ _ => Nat.le_refl _)
  rw [gates_len] at x
  dsimp only [compile,cap]
  rw [a,b,collect_val]
  refine ⟨?_,by omega⟩
  exact congrArg (fun l => FromTriple.Formula.mk C.triple.atoms.seq (demand C.target::l))
    (rows_eq C (finite q).seq)

#print axioms compile_ok
end MDBudget.FromCircuit
