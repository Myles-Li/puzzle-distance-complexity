-- SPDX-License-Identifier: MIT
-- 按声明生成显式有限域，保持每句的字面次序和声明顺序。
import MDFNamed
namespace MDBudget.Named
open DirectedTRVB MDFlow MDFlow.Input
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
variable {A B : Type} {P : A → Prop}

def stamp : (xs : List A) → (∀ a∈xs,P a) → Bill (List (Subtype P))
  | [],_ => .one []
  | x::xs,h =>
    let r := stamp xs (fun a m => h a (List.mem_cons_of_mem _ m))
    ⟨⟨x,h x (List.mem_cons_self _ _)⟩::r.val,r.time+2⟩

theorem stamped (xs : List A) (h : ∀ a∈xs,P a) :
    (stamp xs h).val.map Subtype.val=xs ∧ (stamp xs h).time=2*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have t := ih (fun a m => h a (List.mem_cons_of_mem _ m))
    simp only [stamp,List.map_cons,t.1,t.2,List.length_cons,Nat.mul_succ]
    exact ⟨trivial,by first | trivial | omega⟩

theorem apart_of_image (f : A → B) (xs : List A) (h : Apart (xs.map f)) : Apart xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨fun m => h.1 (List.mem_map.mpr ⟨x,m,rfl⟩),ih h.2⟩

variable (s : Form)
abbrev Name := {i : Int // i∈s.names}
abbrev VLit := Name s × Bool
abbrev Index := Fin s.rows.length

def listNames : Bill (List (Name s)) := stamp s.names (fun _ h => h)
theorem names_ok :
    (listNames s).val.map Subtype.val=s.names ∧ (listNames s).time=2*s.names.length+1 :=
  stamped s.names (fun _ h => h)

def atoms (h : Well s) : Enum (Name s) where
  seq := (listNames s).val
  every := by
    intro i
    have m : i.val∈(listNames s).val.map Subtype.val := (names_ok s).1.symm ▸ i.property
    obtain ⟨j,k,e⟩ := List.mem_map.mp m
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    change j=i at e
    subst j
    exact k
  clean := apart_of_image Subtype.val _ (by rw [(names_ok s).1];exact h.1)

theorem atom_count (h : Well s) : (atoms s h).seq.length=s.names.length := by
  have t := congrArg List.length (names_ok s).1
  rw [List.length_map] at t
  exact t

def erase (a : VLit s) : Lit := (a.1.val,a.2)

def promote (a : {l : Lit // l.1∈s.names}) : VLit s := (⟨a.val.1,a.property⟩,a.val.2)

def row (c : Clause) (h : ∀ a∈c,a.1∈s.names) : Bill (List (VLit s)) :=
  (stamp c h).bind (MDBudget.Input.mapB (promote s))

theorem row_ok (c : Clause) (h : ∀ a∈c,a.1∈s.names) :
    (row s c h).val.map (erase s)=c ∧ (row s c h).time=4*c.length+3 := by
  have a := stamped c h
  have b := MDBudget.Input.map_ok (promote s) (stamp c h).val
  have t := congrArg List.length a.1
  rw [List.length_map] at t
  dsimp only [row,Bill.bind]
  rw [b.1,b.2,t,a.2,List.map_map]
  exact ⟨a.1,by omega⟩

def literals (h : Well s) (j : Index s) : List (VLit s) :=
  (row s (s.rows.get j) (h.2 _ (List.get_mem _ _ _)).2).val

theorem erase_lit (h : Well s) (j : Index s) :
    (literals s h j).map (erase s)=s.rows.get j := (row_ok s _ _).1

def source (h : Well s) : Short.CNF (Name s) (Index s) where
  atoms := atoms s h
  clauses := finite s.rows.length
  row := literals s h
  three := by
    intro j
    have t := (h.2 _ (List.get_mem s.rows j.val j.isLt)).1
    rw [←erase_lit s h j,List.length_map] at t
    exact t

#print axioms erase_lit
end MDBudget.Named
