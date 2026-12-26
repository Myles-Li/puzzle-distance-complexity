-- SPDX-License-Identifier: MIT
-- 方向串的正向编译只读原始声明、子句和待写入的布尔值。
import MDFMoreRaw
namespace MDBudget.Named
open MDFlow.Short MDJoin
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6000
variable (s : Form) (h : Well s) (b : Bool) (ys : Labels)

def convert := (table s h).bind FromShort.compile

theorem converted :
    (convert s h).val=FromTriple.encode (source s h).triple ∧
    (convert s h).time≤scanCost s.names.length s.rows.length+
      FromShort.cost s.names.length s.rows.length+1 := by
  obtain ⟨a,c⟩ := table_ok s h
  obtain ⟨u,v⟩ := FromShort.compile_ok (source s h)
  have i : (source s h).atoms.seq.length=s.names.length := atom_count s h
  have j : (source s h).clauses.seq.length=s.rows.length := MDFlow.finite_size _
  rw [i,j] at v
  dsimp only [convert,Bill.bind]
  rw [a,v]
  exact ⟨u,by omega⟩

theorem provided : Forward.Ready (convert s h).val (prepared s ys).val :=
  ⟨(source s h).triple,adjoin (readLabel s ys),(converted s h).1,prepared_val s h ys⟩

@[nospecialize,noinline] def transmit {I J : Type} [DecidableEq I] [DecidableEq J]
    (flag : Bool) (a : FromTriple.Formula I J) (xs : List (I × Bool))
    (t : Forward.Ready a xs) := Forward.submit flag a xs t

def solve :=
  let f := convert s h
  let a := prepared s ys
  let u := transmit b f.val a.val (provided s h ys)
  Bill.mk u.val.steps (f.time+a.time+u.time+1)

theorem congruent {I J : Type} [DecidableEq I] [DecidableEq J]
    {a d : FromTriple.Formula I J} {x y : List (I × Bool)}
    (p : Forward.Ready a x) (q : Forward.Ready d y) (u : a=d) (v : x=y) :
    transmit b a x p=Forward.submit b d y q := by
  subst d y
  rfl

def writingCost (b : Bool) (v r : Nat) :=
  scanCost v r+FromShort.cost v r+1+((v+3)*v+2*v+3)+Forward.cap b (v+1) (r+1)+1

theorem solves (x : Name s → Bool) (p : Satisfies s x) :
    let u := solve s h b (answer s x)
    u.val=word (source s h) b x ∧
    u.time≤writingCost b s.names.length s.rows.length := by
  let f := source s h
  have q := f.forward x ((direct s h x).mpr p)
  have u := Forward.generated f.triple (adjoin x) b q.1
  have t := prepared_val s h (answer s x)
  rw [lookup s h x] at t
  have e := congruent b (provided s h (answer s x))
    (Forward.ready f.triple (adjoin x)) (converted s h).1 t
  have i : f.atoms.seq.length=s.names.length := atom_count s h
  have j : f.clauses.seq.length=s.rows.length := MDFlow.finite_size _
  dsimp only at u
  rw [f.sizes.1,f.sizes.2,i,j] at u
  dsimp only [solve,writingCost]
  rw [e,u.1]
  refine ⟨?_,Nat.succ_le_succ (Nat.add_le_add
    (Nat.add_le_add (converted s h).2 (prepared_time s h x)) u.2)⟩
  cases b <;> rfl

#print axioms solves
end MDBudget.Named
