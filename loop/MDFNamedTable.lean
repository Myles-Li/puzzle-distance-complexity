-- SPDX-License-Identifier: MIT
-- 从声明名表和原始子句表生成经验证的无重命名短句表。所有扫描都有记录费用。
import MDFNamedCount
namespace MDBudget.Named
open MDFlow MDFlow.Input
open MDBudget.Input (get get_ok size size_ok finiteWith finiteWith_ok)
set_option maxHeartbeats 700000
variable (s : Form)

theorem row_eq {a b : Clause} (h : ∀ l∈a,l.1∈s.names)
    (k : ∀ l∈b,l.1∈s.names) (e : a=b) : row s a h=row s b k := by
  subst b
  rfl

def indexed (h : Well s) (j : Index s) : Bill (Index s × List (VLit s)) :=
  let a := get s.rows j
  have g : a.val∈s.rows := (get_ok s.rows j).1.symm ▸ List.get_mem s.rows j.val j.isLt
  let b := row s a.val (h.2 a.val g).2
  ⟨(j,b.val),a.time+b.time+1⟩

theorem indexed_ok (h : Well s) (j : Index s) :
    (indexed s h j).val=FromShort.item (source s h) j ∧
    (indexed s h j).time≤s.rows.length+16 := by
  obtain ⟨a,b⟩ := get_ok s.rows j
  have u := h.2 (s.rows.get j) (List.get_mem _ _ _)
  dsimp only [indexed]
  rw [row_eq s _ u.2 a,(row_ok s _ _).2]
  exact ⟨rfl,by omega⟩

def table (h : Well s) : Bill (FromShort.Table (Name s) (Index s)) :=
  let a := listNames s
  let e := finiteWith (size s.rows) (size_ok s.rows).1
  let r := e.bind (Bill.each (indexed s h))
  ⟨⟨a.val,r.val⟩,a.time+r.time+1⟩

def scanCost (v m : Nat) := 2*v+2*(m*m)+19*m+7

theorem table_ok (h : Well s) :
    (table s h).val=FromShort.encode (source s h) ∧
    (table s h).time≤scanCost s.names.length s.rows.length := by
  have u := finiteWith_ok (size s.rows) (size_ok s.rows).1
  have w := Bill.each_time (indexed s h) (finite s.rows.length).seq
    (s.rows.length+16) (fun j _ => (indexed_ok s h j).2)
  rw [finite_size,Nat.add_mul,Nat.add_mul] at w
  dsimp only [table,Bill.bind]
  rw [u.1,u.2,(size_ok s.rows).2,(names_ok s).2,Bill.each_val]
  simp only [(indexed_ok s h _).1,scanCost]
  exact ⟨rfl,by omega⟩

#print axioms table_ok
end MDBudget.Named
