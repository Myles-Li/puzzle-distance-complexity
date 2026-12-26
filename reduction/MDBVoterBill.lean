-- SPDX-License-Identifier: MIT
import MDBVoters
import MDFEvaluate
/-!
从有序电路实表构造三槽公式，另求全零输入对应的唯一满足赋值。
首个变量是输出的反值。初始变量和门表不得删去无用项。
-/
namespace MDBudget.Ballot
open MDFlow.Boolean MDFlow.Bip.Source MDBudget.Input
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5500
variable {I : Type} {q : Nat}
abbrev Rows (I : Type) (q : Nat) := FromTriple.Formula (V I q) (R q)
abbrev Names (I : Type) (q : Nat) := List (V I q × Bool)

def newRow (z : Signal I q) (a : FromCircuit.Constraint I q) :
    FromTriple.Row (V I q) (R q) :=
  match a.1 with
  | none => (some none,(none,false),(some z,false),(some z,false))
  | some _ => (some a.1,lift a.2.1,lift a.2.2.1,lift a.2.2.2)

def lifted (t : FromCircuit.Table I q) : Bill (Rows I q) :=
  let f := FromCircuit.compile t
  let xs := mapB some f.val.atoms
  let cs := mapB (newRow t.target) f.val.clauses
  ⟨⟨none::xs.val,(none,(none,true),(some t.target,true),(some t.target,true))::cs.val⟩,
    f.time+xs.time+cs.time+3⟩

def rowCost (v q : Nat) := FromCircuit.cap v q+2*(v+q)+2*(3*q+1)+5

theorem lifted_ok (D : Circuit I q) :
    (lifted (FromCircuit.encode D)).val=FromTriple.encode (form D) ∧
    (lifted (FromCircuit.encode D)).time≤rowCost D.inputs.seq.length q := by
  have h := FromCircuit.compile_ok D
  have t : newRow D.target ∘ FromTriple.row D.triple=FromTriple.row (form D) ∘ some := by
    funext j
    cases j <;> rfl
  dsimp only [lifted]
  rw [h.1,(map_ok _ _).1,(map_ok _ _).1,(map_ok _ _).2,(map_ok _ _).2,
    FromTriple.rowLen,D.sizes.2]
  constructor
  · change FromTriple.Formula.mk _ (_::(D.triple.clauses.seq.map
      (FromTriple.row D.triple)).map (newRow D.target))=_
    rw [List.map_map,t,←List.map_map]
    rfl
  have w : (FromTriple.encode D.triple).atoms.length=D.inputs.seq.length+q := D.sizes.1
  rw [w,rowCost]
  omega

variable [DecidableEq I]

def assignment (t : FromCircuit.Table I q) (labels : List (I × Bool)) : Bill (Names I q) :=
  let a := FromCircuit.evaluate t labels
  let z := Bill.seek t.target false a.val
  let b := mapB (fun p => (some p.1,p.2)) a.val
  ⟨(none,!z.val)::b.val,a.time+z.time+b.time+2⟩

def choiceCost (v q : Nat) := FromCircuit.evalCost v q+3*(v+q)+4

theorem assignment_ok (D : Circuit I q) (x : I → Bool) (h : D.Ordered) :
    let a := assignment (FromCircuit.encode D) (D.inputs.seq.map (fun i => (i,x i)))
    a.val=Priority.input (form D) (record D x) ∧ a.time≤choiceCost D.inputs.seq.length q := by
  have k := FromCircuit.table_eval D x h
  have z := Bill.seek_spec D.target false D.triple.atoms.seq (D.eval x)
    (D.triple.atoms.every D.target)
  have u := Bill.seek_time D.target false (D.triple.atoms.seq.map (fun i => (i,D.eval x i)))
  have w : D.triple.atoms.seq.length=D.inputs.seq.length+q := D.sizes.1
  rw [List.length_map,w] at u
  dsimp only [assignment]
  rw [k.1,(map_ok _ _).1,(map_ok _ _).2,List.length_map,w]
  change (none,!(Bill.seek D.target false _).val)::_=_ ∧
    _+(Bill.seek D.target false _).time+_+_≤_
  rw [z]
  constructor
  · simp only [Priority.input,form,MDFlow.optional,List.map_cons,List.map_map,
      Function.comp_def,record,Circuit.accepts]
  unfold choiceCost
  omega

def prepare (t : FromCircuit.Table I q) : Bill (Rows I q × Names I q) :=
  let f := lifted t
  let s := mapB (fun i => (i,false)) t.inputs
  let a := assignment t s.val
  ⟨(f.val,a.val),f.time+s.time+a.time+1⟩

def price (v q : Nat) := rowCost v q+2*v+choiceCost v q+2

theorem prepared (D : Circuit I q) (h : D.Ordered) :
    let a := prepare (FromCircuit.encode D)
    a.val=(FromTriple.encode (form D),Priority.input (form D) (record D (fun _ => false))) ∧
    a.time≤price D.inputs.seq.length q := by
  have k := lifted_ok D
  have u := assignment_ok D (fun _ => false) h
  dsimp only at u
  dsimp only [prepare]
  rw [(map_ok _ _).1,(map_ok _ _).2,k.1]
  change (_, (assignment _ (D.inputs.seq.map _)).val)=_ ∧
    _+(2*D.inputs.seq.length+1)+(assignment _ (D.inputs.seq.map _)).time+_≤_
  rw [u.1,price]
  exact ⟨rfl,by omega⟩

#print axioms lifted_ok
#print axioms assignment_ok
#print axioms prepared
end MDBudget.Ballot
