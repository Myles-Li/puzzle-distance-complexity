-- SPDX-License-Identifier: MIT
-- 用原始满足赋值写出有指定最短解的另一条解。
import MDFShortReader
namespace MDBudget.Extra
open MDFlow.Bip.Source
open MDBudget.Input (mapB map_ok append append_ok)
set_option maxHeartbeats 650000
variable {I J : Type} [DecidableEq I]

def valueAt (xs : List (I × Bool)) (r : FromTriple.Row I J) : Bill (Var I J × Bool) :=
  let p := Bill.seek r.2.1.1 false xs
  let q := Bill.seek r.2.2.1.1 false xs
  let b := decide (p.val=r.2.1.2) || decide (q.val=r.2.2.1.2)
  ⟨(y r.1,b),p.time+q.time+1⟩

def extend (t : FromTriple.Formula I J) (xs : List (I × Bool)) : Bill (Bits I J) :=
  let p := mapB (fun a => (x (J:=J) a.1,a.2)) xs
  let q := Bill.each (valueAt xs) t.clauses
  let u := append p.val q.val
  ⟨(none,false)::u.val,p.time+q.time+u.time+1⟩

def extendCost (v r : Nat) := (2*v+4)*r+3*v+4

variable (F : MDFlow.Triple I J) (z : I → Bool)

theorem value_ok (j : J) :
    (valueAt (Priority.input F z) (FromTriple.row F j)).val=(y j,aux F z j) := by
  dsimp only [valueAt,Priority.input,FromTriple.row,aux]
  rw [Bill.seek_spec _ _ _ _ (F.atoms.every _),Bill.seek_spec _ _ _ _ (F.atoms.every _)]

theorem value_time (r : FromTriple.Row I J) :
    (valueAt (Priority.input F z) r).time≤2*n F+3 := by
  have p := Bill.seek_time r.2.1.1 false (Priority.input F z)
  have q := Bill.seek_time r.2.2.1.1 false (Priority.input F z)
  have l : (Priority.input F z).length=n F := by simp [Priority.input,n]
  rw [l] at p q
  dsimp only [valueAt]
  omega

theorem extend_ok :
    let u := extend (FromTriple.encode F) (Priority.input F z)
    u.val=Priority.input (add F) (encode F (some z)) ∧ u.time≤extendCost (n F) (m F) := by
  have h := Bill.each_time (valueAt (Priority.input F z)) (FromTriple.encode F).clauses
    (2*n F+3) (fun r _ => value_time F z r)
  have b : (Priority.input F z).length=n F := by simp [Priority.input,n]
  rw [FromTriple.rowLen] at h
  dsimp only [extend]
  rw [(append_ok _ _).1,(append_ok _ _).2,(map_ok _ _).1,(map_ok _ _).2,List.length_map,b]
  constructor
  · rw [Bill.each_val]
    simp only [FromTriple.encode,List.map_map,Function.comp_def,value_ok]
    simp only [Priority.input,add,MDFlow.optional,MDFlow.union,List.map_cons,List.map_append,
      List.map_map,Function.comp_def]
    rfl
  unfold extendCost
  rw [show 2*n F+3+1=2*n F+4 by omega] at h
  omega

#print axioms extend_ok
end MDBudget.Extra
