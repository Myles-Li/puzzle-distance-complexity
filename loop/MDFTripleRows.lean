-- SPDX-License-Identifier: MIT
-- 输入显式列出变量表和三槽子句，不删重，不假定所有变量都出现。
import MDFProductBill
namespace MDBudget.FromTriple
open MDFlow MDFlow.Bip MDFlow.Bip.Source DirectedTRVB
open MDBudget.Input (size_ok finiteWith finiteWith_ok doubleB double_ok unionB union_ok)
variable {I J : Type}

abbrev Row (I J : Type) := J × Token I × Token I × Token I
structure Formula (I J : Type) where
  atoms : List I
  clauses : List (Row I J)

def row (F : Triple I J) (j : J) : Row I J :=
  (j,F.lit j .a,F.lit j .b,F.lit j .c)

def encode (F : Triple I J) : Formula I J :=
  ⟨F.atoms.seq,F.clauses.seq.map (row F)⟩

def copiesLen (d : Nat) (z : Bool) := if z then 2*d+1 else d+1

def count (f : Formula I J) (z : Bool) : Bill Nat :=
  let a := Input.size f.atoms
  ⟨copiesLen a.val z,a.time+1⟩

theorem count_eq (f : Formula I J) (z : Bool) :
    (count f z).val=copiesLen f.atoms.length z := by
  dsimp only [count]
  rw [(size_ok _).1]

def copies (f : Formula I J) (z : Bool) :=
  finiteWith (count f z) (count_eq f z)

def rangeCost (d k : Nat) := d+4+k*k+k

theorem copies_ok (f : Formula I J) (z : Bool) :
    (copies f z).val=(finite (copiesLen f.atoms.length z)).seq ∧
    (copies f z).time=rangeCost f.atoms.length (copiesLen f.atoms.length z) := by
  obtain ⟨a,b⟩ := finiteWith_ok (count f z) (count_eq f z)
  refine ⟨a,?_⟩
  rw [copies,b]
  dsimp only [count,rangeCost]
  rw [(size_ok _).2]
  omega

def tokenB (f : Formula I J) := doubleB (.one f.atoms)
def groupB (f : Formula I J) :=
  unionB (.one f.atoms) (mapP Prod.fst (.one f.clauses))

theorem rowLen (F : Triple I J) : (encode F).clauses.length=m F :=
  List.length_map _ _

theorem token_ok (F : Triple I J) :
    (tokenB (encode F)).val=(tokens F).seq ∧
    (tokenB (encode F)).time≤5*n F+3 := by
  obtain ⟨a,b⟩ := double_ok (.one F.atoms.seq) F.atoms rfl
  refine ⟨a,?_⟩
  change (doubleB (.one F.atoms.seq)).time≤_
  change (doubleB (.one F.atoms.seq)).time≤1+5*n F+2 at b
  omega

theorem group_ok (F : Triple I J) :
    (groupB (encode F)).val=(groups F).seq ∧
    (groupB (encode F)).time=3*n F+4*m F+8 := by
  obtain ⟨a,b⟩ := mapP_ok Prod.fst (.one (encode F).clauses)
  have u : (mapP Prod.fst (.one (encode F).clauses)).val=F.clauses.seq := by
    rw [a]
    simp [encode,row,Bill.one,List.map_map,Function.comp_def]
  obtain ⟨x,y⟩ := union_ok (.one (encode F).atoms) _ F.atoms F.clauses rfl u
  rw [groupB,y,b]
  dsimp only [Bill.one]
  rw [rowLen,n,m]
  exact ⟨x,by omega⟩

#print axioms copies_ok
#print axioms group_ok
end MDBudget.FromTriple
