-- SPDX-License-Identifier: MIT
-- 只读输入枚举表与每句至多三个文字，产生三槽实表。
import MDFShort
import MDFTripleBudget
namespace MDBudget.FromShort
open MDFlow MDFlow.Short
variable {I J : Type}

structure Table (I J : Type) where
  atoms : List I
  rows : List (J × List (I × Bool))

def item (F : CNF I J) (j : J) := (j,F.row j)
def encode (F : CNF I J) : Table I J :=
  ⟨F.atoms.seq,F.clauses.seq.map (item F)⟩

def convert (w : J × List (I × Bool)) : FromTriple.Row (Option I) (Option J) :=
  (some w.1,fill w.2 .a,fill w.2 .b,fill w.2 .c)

def unit : FromTriple.Row (Option I) (Option J) := (none,(none,true),(none,true),(none,true))

def compile (t : Table I J) : Bill (FromTriple.Formula (Option I) (Option J)) :=
  let a := Bill.each (fun i => .one (some i)) t.atoms
  let b := Bill.each (fun w => .one (convert w)) t.rows
  ⟨⟨none::a.val,unit::b.val⟩,a.time+b.time+1⟩

def cost (v m : Nat) := 2*v+2*m+3

theorem compile_ok (F : CNF I J) :
    (compile (encode F)).val=FromTriple.encode F.triple ∧
    (compile (encode F)).time=cost F.atoms.seq.length F.clauses.seq.length := by
  have a := Bill.each_uniform (fun i => .one (some i)) F.atoms.seq 1 (fun _ _ => rfl)
  have b := Bill.each_uniform (fun w => .one (convert w)) (encode F).rows 1 (fun _ _ => rfl)
  dsimp only [compile]
  rw [Bill.each_val,Bill.each_val,b]
  change _ ∧ (Bill.each _ F.atoms.seq).time+_+1=_
  rw [a]
  simp only [cost,encode,List.length_map,List.map_map,FromTriple.encode,CNF.triple,
    MDFlow.optional,List.map_cons,Bill.one]
  exact ⟨rfl,by omega⟩

#print axioms compile_ok
end MDBudget.FromShort
