-- SPDX-License-Identifier: MIT
-- 输出真值使用原整数名字。按序读回不需要附带合法性证明或查找原子编号。
import MDFNamedReport
namespace MDBudget.Named
open MDFlow MDJoin PriorityBoard Match Marker
set_option maxHeartbeats 700000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6000

theorem rename {A B : Type} (f : A → B) (m : Array Bool) (j : Nat) (xs : List A) :
    (collect m j (xs.map f)).val=(collect m j xs).val.map (fun p => (f p.1,p.2)) := by
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,collect,ih]

theorem rename_bits {A B : Type} (f : A → B) (n : Nat) (xs : List A) (b : Bool)
    (ds : List Arrow.Dir) :
    (FromShort.readBits n (xs.map f) b ds).val=
      Option.map (fun ys => ys.map (fun p => (f p.1,p.2))) (FromShort.readBits n xs b ds).val := by
  simp only [FromShort.readBits,List.length_map,rename]
  split <;> rfl

variable (s : Form)

def answer (x : Name s → Bool) := (listNames s).val.map (fun i => (i.val,x i))

theorem put_back (h : Well s) (n : Nat) (b : Bool) (ds : List Arrow.Dir) (x : Name s → Bool)
    (u : (FromShort.readBits n (source s h).atoms.seq b ds).val=
      some (records (source s h).atoms.seq x)) :
    (FromShort.readBits n s.names b ds).val=some (answer s x) := by
  have a := rename_bits Subtype.val n (source s h).atoms.seq b ds
  have m : (source s h).atoms.seq.map Subtype.val=s.names := (names_ok s).1
  rw [m,u] at a
  rw [a]
  simp only [Option.map,records,List.map_map]
  rfl

theorem accepted_word {I J : Type} [DecidableEq I] [DecidableEq J]
    (F : MDFlow.Triple I J) (v : List (Bool × Bool)) :
    (Raster.accept (side (box F)) (cells F) none v).val=true ↔
      strict (box F) (v.map Test.symbol) := by
  rw [Raster.accepted (solid (box F)) (packed F) none,strict,List.length_map]
  rfl

theorem other_word {I J : Type} [DecidableEq I] [DecidableEq J]
    (F : MDFlow.Triple I J) (v : List (Bool × Bool))
    (h : (Raster.other (side (box (Extra.add F))) (cells (Extra.add F)) (known F) v).val=true) :
    shortest (box (Extra.add F)) (v.map Test.symbol) ∧ v.map Test.symbol≠known F := by
  obtain ⟨_,g,w⟩ := (Raster.other_val v).mp h
  have a := (accepted_word (Extra.add F) v).mp g
  refine ⟨⟨a.1,?_⟩,w⟩
  rw [a.2]
  exact path _ a

theorem tracked (h : Well s) (b : Bool) (p : Puzzle) (v : List (Bool × Bool))
    (e : (issue s b).val=some p) (a : (witness b p v).val=true) :
    let f := source s h
    let ds := v.map Test.symbol
    let z := FromShort.readBits p.n s.names b ds
    z.time=2*v.length+5*s.names.length+13 ∧
    ∃ x,Satisfies s x ∧ z.val=some (answer s x) ∧
      (if b then FromShort.more f x else FromShort.run f x)=ds := by
  have w := Option.some.inj (e.symm.trans (accepted s b h).1)
  subst p
  dsimp only
  rw [FromShort.readTime,List.length_map]
  refine ⟨rfl,?_⟩
  let f := source s h
  cases b
  · have g : (certified s false h).val=puzzle f.triple (spare f.triple) :=
      (FromShort.display f false).1
    rw [g] at a ⊢
    rw [witness,if_neg (by decide : false≠true)] at a
    dsimp only [puzzle] at a ⊢
    have t := (accepted_word f.triple v).mp a
    obtain ⟨_,x,d,k,l⟩ := FromShort.strict_read f _ t
    refine ⟨x,(direct s h x).mp d,put_back s h _ false _ x k,?_⟩
    rw [if_neg (by decide : false≠true)]
    exact l
  have g : (certified s true h).val=puzzle (Extra.add f.triple) (known f.triple) :=
    (FromShort.display f true).1
  rw [g] at a ⊢
  rw [witness,if_pos rfl] at a
  dsimp only [puzzle] at a ⊢
  have t := other_word f.triple v a
  obtain ⟨x,d,k,l⟩ := (FromShort.shortest_read f _ t.1).2.2 t.2
  refine ⟨x,(direct s h x).mp d,put_back s h _ true _ x k,?_⟩
  rw [if_pos rfl]
  exact l

#print axioms tracked
end MDBudget.Named
