-- SPDX-License-Identifier: MIT
-- 扁平化姓名表并从首个同名记录取得编号。每次使用可重新扫描，避免假设散列表。
import MDFScan
namespace MDBudget.Input
open MDFlow MDFlow.Input

def keysB : Raw → Bill (List Int)
  | [] => .one []
  | c::cs =>
    let h := Bill.each (fun l : Lit => .one l.1) c
    let t := keysB cs
    let u := append h.val t.val
    ⟨u.val,h.time+t.time+u.time+1⟩

theorem keys_ok (cs : Raw) :
    (keysB cs).val=names cs ∧
    (keysB cs).time=3*(names cs).length+3*cs.length+1 := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    have h := Bill.each_uniform (fun l : Lit => .one l.1) c 1 (by intros; rfl)
    have e : names (c::cs)=c.map Prod.fst++names cs := by
      rw [names,List.join_cons,List.map_append]; rfl
    rw [keysB,e]
    simp only [h]
    simp only [(append_ok _ _).1,(append_ok _ _).2,ih.1,ih.2,h,Bill.each_val,
      List.length_cons,List.length_append,List.length_map,Bill.one]
    exact ⟨trivial,by omega⟩

def total (cs : Raw) : Bill Nat := (keysB cs).bind size

theorem total_ok (cs : Raw) :
    (total cs).val=(names cs).length ∧
    (total cs).time=4*(names cs).length+3*cs.length+3 := by
  simp only [total,Bill.bind,(size_ok _).1,(size_ok _).2,(keys_ok _).1,(keys_ok _).2]
  exact ⟨trivial,by omega⟩

def index (x : Int) : (xs : List Int) → Bill (Fin (xs.length+1))
  | [] => .one 0
  | i::xs => if x=i then .one 0 else
    let t := index x xs
    ⟨t.val.succ,t.time+1⟩

theorem index_ok (x : Int) (xs : List Int) :
    (index x xs).val=entry x xs ∧ (index x xs).time≤xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons i xs ih =>
    by_cases h : x=i
    · simp [index,entry,h,Bill.one]
    rw [index,entry,if_neg h,if_neg h]
    exact ⟨congrArg Fin.succ ih.1,Nat.succ_le_succ ih.2⟩

def encoded (cs : Raw) (l : Lit) : Bill (Atom cs × Bool) :=
  let ns := keysB cs
  let j := index l.1 ns.val
  ⟨(⟨j.val.val,by
    have h := j.val.isLt
    dsimp [j,ns] at *
    rw [(keys_ok cs).1] at *
    exact h⟩,l.2),ns.time+j.time+1⟩

def fresh (cs : Raw) (b : Bool) : Bill (Atom cs × Bool) :=
  let r := total cs
  ⟨(⟨r.val,by dsimp [r];rw [(total_ok cs).1];omega⟩,b),r.time+1⟩

def wordCost (cs : Raw) := 4*(names cs).length+3*cs.length+4

theorem encoded_ok (cs : Raw) (l : Lit) :
    (encoded cs l).val=encode cs l ∧ (encoded cs l).time≤wordCost cs := by
  constructor
  · apply Prod.ext
    · apply Fin.ext
      change (index l.1 (keysB cs).val).val.val=(entry l.1 (names cs)).val
      rw [(index_ok _ _).1,(keys_ok _).1]
    · rfl
  · dsimp only [encoded,wordCost]
    rw [(keys_ok cs).2,(keys_ok cs).1]
    have h := (index_ok l.1 (names cs)).2
    omega

theorem fresh_ok (cs : Raw) (b : Bool) :
    (fresh cs b).val=(dummy cs,b) ∧ (fresh cs b).time=wordCost cs := by
  constructor
  · apply Prod.ext
    · exact Fin.ext (total_ok cs).1
    · rfl
  · dsimp only [fresh,wordCost]
    rw [(total_ok cs).2]


def padB (cs : Raw) (c : Clause) : Place → Bill (Atom cs × Bool)
  | .a => match c with
    | [] => fresh cs false
    | x::_ => encoded cs x
  | .b => match c with
    | [] => fresh cs false
    | [x] => encoded cs x
    | _::y::_ => encoded cs y
  | .c => match c with
    | [] => fresh cs false
    | [x] => encoded cs x
    | [_,y] => encoded cs y
    | _::_::z::_ => encoded cs z

theorem pad_ok (cs : Raw) (c : Clause) (p : Place) :
    (padB cs c p).val=padded cs c p ∧ (padB cs c p).time≤wordCost cs := by
  cases p <;> simp only [padB,padded] <;> split <;>
    first | exact encoded_ok _ _ | exact ⟨(fresh_ok cs false).1,Nat.le_of_eq (fresh_ok cs false).2⟩

def literalB (cs : Raw) : Row cs → Place → Bill (Atom cs × Bool)
  | none,_ => fresh cs true
  | some j,p =>
    let c := get cs j
    let t := padB cs c.val p
    ⟨t.val,c.time+t.time+1⟩

def literalCost (cs : Raw) := wordCost cs+cs.length+1

theorem literal_ok (cs : Raw) (j : Row cs) (p : Place) :
    (literalB cs j p).val=literal cs j p ∧ (literalB cs j p).time≤literalCost cs := by
  cases j with
  | none => exact ⟨(fresh_ok cs true).1,
      by rw [literalB,(fresh_ok cs true).2,literalCost];omega⟩
  | some j =>
    dsimp only [literalB,literal,literalCost]
    rw [(get_ok cs j).1]
    have g := (get_ok cs j).2
    have h := pad_ok cs (cs.get j) p
    exact ⟨h.1,by omega⟩

#print axioms literal_ok
end MDBudget.Input
