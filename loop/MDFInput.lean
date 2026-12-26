-- SPDX-License-Identifier: MIT
-- 原始输入允许任意整数变量名、重复文字和长度零至三的子句。
import MDFMonotone
namespace MDFlow.Input
open DirectedTRVB

abbrev Lit := Int × Bool
abbrev Clause := List Lit
abbrev Raw := List Clause

def Sat (cs : Raw) : Prop := ∃ v : Int → Bool, ∀ c, c∈cs → ∃ l, l∈c ∧ v l.1=l.2
def Three (cs : Raw) : Prop := ∀ c, c∈cs → c.length≤3

def names (cs : Raw) := cs.join.map Prod.fst

def entry (x : Int) : (xs : List Int) → Fin (xs.length+1)
  | [] => 0
  | i::xs => if x=i then 0 else (entry x xs).succ

def fill (v : Int → Bool) (xs : List Int) (i : Fin (xs.length+1)) : Bool :=
  ((xs.get? i.val).map v).getD true

theorem accurate (x : Int) (xs : List Int) (m : x∈xs) :
    xs.get? (entry x xs).val=some x := by
  induction xs with
  | nil => simp at m
  | cons i xs ih =>
    by_cases h : x=i
    · subst x; simp [entry]
    · rw [entry,if_neg h]
      exact ih ((List.mem_cons.mp m).resolve_left h)

theorem present {cs : Raw} {c : Clause} {l : Lit} (h : c∈cs) (m : l∈c) :
    l.1∈names cs := by
  apply List.mem_map.mpr
  refine ⟨l,?_,rfl⟩
  induction cs with
  | nil => simp at h
  | cons u cs ih =>
    rw [List.join_cons,mem_plus]
    rcases List.mem_cons.mp h with rfl|e
    · exact Or.inl m
    · exact Or.inr (ih e)

theorem names_size {cs : Raw} (h : Three cs) : (names cs).length≤3*cs.length := by
  rw [names,List.length_map]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have a := h _ (List.mem_cons_self _ _)
    have t := ih (fun u m => h _ (List.mem_cons_of_mem c m))
    rw [List.join_cons,List.length_append,List.length_cons]
    omega

-- 加一个新原子及一个迫使它为真的单位子句，空子句则强迫同一原子为假。
abbrev Atom (cs : Raw) := Fin ((names cs).length+1)
abbrev Row (cs : Raw) := Option (Fin cs.length)
def dummy (cs : Raw) : Atom cs := ⟨(names cs).length,by omega⟩
def encode (cs : Raw) (l : Lit) : Atom cs × Bool := (entry l.1 (names cs),l.2)
def padded (cs : Raw) (c : Clause) : Place → Atom cs × Bool
  | .a => match c with
    | [] => (dummy cs,false)
    | x::_ => encode cs x
  | .b => match c with
    | [] => (dummy cs,false)
    | [x] => encode cs x
    | _::y::_ => encode cs y
  | .c => match c with
    | [] => (dummy cs,false)
    | [x] => encode cs x
    | [_,y] => encode cs y
    | _::_::z::_ => encode cs z

def literal (cs : Raw) : Row cs → Place → Atom cs × Bool
  | none,_ => (dummy cs,true)
  | some j,p => padded cs (cs.get j) p

def triple (cs : Raw) : Triple (Atom cs) (Row cs) :=
  ⟨finite _,optional (finite _),literal cs⟩

theorem padding {cs : Raw} {c : Clause} {l : Lit} (h : c.length≤3) (m : l∈c) :
    ∃ p, padded cs c p=encode cs l := by
  cases c with
  | nil => simp at m
  | cons x xs =>
    rcases List.mem_cons.mp m with rfl|n
    · exact ⟨.a,rfl⟩
    cases xs with
    | nil => simp at n
    | cons y ys =>
      rcases List.mem_cons.mp n with rfl|k
      · exact ⟨.b,rfl⟩
      cases ys with
      | nil => simp at k
      | cons z zs =>
        rcases List.mem_cons.mp k with rfl|w
        · exact ⟨.c,rfl⟩
        cases zs <;> simp at h w

theorem unpad (cs : Raw) (x : Lit) (xs : Clause) (p : Place) :
    ∃ l, l∈x::xs ∧ padded cs (x::xs) p=encode cs l := by
  cases p with
  | a => exact ⟨x,List.mem_cons_self _ _,rfl⟩
  | b =>
    cases xs with
    | nil => exact ⟨x,List.mem_cons_self _ _,rfl⟩
    | cons y _ => exact ⟨y,List.mem_cons_of_mem _ (List.mem_cons_self _ _),rfl⟩
  | c =>
    cases xs with
    | nil => exact ⟨x,List.mem_cons_self _ _,rfl⟩
    | cons y ys =>
      cases ys with
      | nil => exact ⟨y,List.mem_cons_of_mem _ (List.mem_cons_self _ _),rfl⟩
      | cons z _ => exact ⟨z,by simp,rfl⟩

#print axioms padding
end MDFlow.Input
