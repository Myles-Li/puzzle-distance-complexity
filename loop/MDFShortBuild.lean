-- SPDX-License-Identifier: MIT
-- 短句实表编译器，输出盘、附带证书与构造费用。
import MDFShortBoard
namespace MDBudget.FromShort
open MDFlow.Short
open MDBudget.PriorityBoard
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 6000
variable {I J : Type} [DecidableEq I] [DecidableEq J] (F : CNF I J)

def Valid (t : Table I J) := ∃ D : CNF I J,t=encode D
theorem valid : Valid (encode F) := ⟨F,rfl⟩
theorem allowed (t : Table I J) (h : Valid t) : Triple.Valid (compile t).val := by
  obtain ⟨G,rfl⟩ := h
  exact ⟨G.triple,(compile_ok G).1⟩

def build (t : Table I J) (h : Valid t) (k : Bool) : Bill Output.Result :=
  let a := compile t
  let b := if k then withKnown a.val (allowed t h) else bare a.val (allowed t h)
  ⟨b.val,a.time+b.time+1⟩

theorem substitute {p q : FromTriple.Formula I J}
    (x : Triple.Valid p) (y : Triple.Valid q) (e : p=q) :
    bare p x=bare q y ∧ withKnown p x=withKnown q y := by
  subst q
  exact ⟨rfl,rfl⟩

theorem output :
    let t := encode F
    let a := build t (valid F) false
    let b := build t (valid F) true
    let v := F.atoms.seq.length
    let r := F.clauses.seq.length
    a.val=result F.triple (spare F.triple) ∧
    a.time≤cost v r+PriorityBoard.cost (v+1) (r+1)+1 ∧
    b.val=result (Extra.add F.triple) (known F.triple) ∧
    b.time≤cost v r+extendedCost (v+1) (r+1)+1 := by
  obtain ⟨e,u⟩ := compile_ok F
  obtain ⟨p,q⟩ := substitute (allowed _ (valid F)) (Triple.valid F.triple) e
  have a := bare_result F.triple
  have b := known_result F.triple
  dsimp only at a b
  rw [F.sizes.1,F.sizes.2] at a b
  dsimp only [build,Bool.false_eq_true,if_false,if_true]
  rw [p,q,u]
  exact ⟨a.1,Nat.succ_le_succ (Nat.add_le_add (Nat.le_refl _) a.2),
    b.1,Nat.succ_le_succ (Nat.add_le_add (Nat.le_refl _) b.2)⟩

#print axioms output
end MDBudget.FromShort
