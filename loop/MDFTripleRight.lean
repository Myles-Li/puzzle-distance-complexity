-- SPDX-License-Identifier: MIT
-- 按叶和组的次序展开右端顶点。内层复制 n+1 份，外层复制 2n+1 份。
import MDFTripleRows
namespace MDBudget.FromTriple
open MDFlow MDFlow.Bip MDFlow.Bip.Source DirectedTRVB
open MDBudget.Input (unionB union_ok)
variable {I J : Type}

theorem token_len (F : Triple I J) : (tokens F).seq.length=2*n F := double_size _
theorem group_len (F : Triple I J) : (groups F).seq.length=n F+m F := union_size _ _
theorem slot_len (F : Triple I J) : (slots F).seq.length=2*n F+3*m F := by
  rw [slots,union_size,token_len,pairs_len]
  rfl

theorem inner (F : Triple I J) :
    (copies (encode F) false).val=(finite (n F+1)).seq ∧
    (copies (encode F) false).time=rangeCost (n F) (n F+1) :=
  copies_ok _ false

theorem outer (F : Triple I J) :
    (copies (encode F) true).val=(finite (δ F)).seq ∧
    (copies (encode F) true).time=rangeCost (n F) (δ F) :=
  copies_ok _ true

def hubsB (f : Formula I J) :=
  unionB (tokenB f) (prodP (groupB f) (copies f false))

def hubLen (d m : Nat) := 2*d+(d+1)*(d+m)
def hubCost (d m : Nat) := 5*d+3+(3*d+4*m+8+rangeCost d (d+1)+prodCost (d+m) (d+1))+
  3*(2*d)+2*((d+1)*(d+m))+4

theorem hub_len (F : Triple I J) : (hubs F).seq.length=hubLen (n F) (m F) := by
  rw [Source.hubs,union_size,token_len,pairs_len,finite_size,group_len,hubLen]

theorem hubs_ok (F : Triple I J) :
    (hubsB (encode F)).val=(hubs F).seq ∧
    (hubsB (encode F)).time≤hubCost (n F) (m F) := by
  obtain ⟨a,b⟩ := token_ok F
  obtain ⟨c,d⟩ := group_ok F
  obtain ⟨x,y⟩ := inner F
  obtain ⟨u,v⟩ := pair_ok _ _ _ _ c x
  obtain ⟨i,j⟩ := union_ok _ _ _ _ a u
  rw [group_len,finite_size,d,y] at v
  rw [token_len,pairs_len,finite_size,group_len] at j
  rw [hubsB,hubCost,j]
  exact ⟨i,by omega⟩

def rightB (f : Formula I J) := prodP (hubsB f) (copies f true)

def rightCost (d m : Nat) :=
  hubCost d m+rangeCost d (2*d+1)+prodCost (hubLen d m) (2*d+1)

theorem right_ok (F : Triple I J) :
    (rightB (encode F)).val=(graph F).right.seq ∧
    (rightB (encode F)).time≤rightCost (n F) (m F) := by
  obtain ⟨a,b⟩ := hubs_ok F
  obtain ⟨x,y⟩ := outer F
  obtain ⟨u,v⟩ := pair_ok _ _ _ _ a x
  rw [hub_len,finite_size,y,δ] at v
  rw [rightB,rightCost]
  exact ⟨u,by omega⟩

#print axioms right_ok
end MDBudget.FromTriple
