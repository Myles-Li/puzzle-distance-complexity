-- SPDX-License-Identifier: MIT
-- 显式变量域上的短句来源。空公式、空子句、未用变量和重文字都直接按语义计数。
import MDFFormulaCount
namespace MDFlow.Short
open DirectedTRVB Bip Bip.Source

structure CNF (I J : Type) where
  atoms : Enum I
  clauses : Enum J
  row : J → List (I × Bool)
  three : ∀ j,(row j).length≤3

variable {I J : Type}

def adjoin (x : I → Bool) : Option I → Bool
  | none => true
  | some i => x i

def read (w : Option I → Bool) : I → Bool := fun i => w (some i)

def lift (l : I × Bool) := (some l.1,l.2)

-- 新原子固定为真，空子句强制它为假。非空句重复最后一个文字。
def fill : List (I × Bool) → Place → Option I × Bool
  | [],_ => (none,false)
  | a::_,.a => lift a
  | [a],_ => lift a
  | _::b::_,.b => lift b
  | [_,b],.c => lift b
  | _::_::c::_,.c => lift c

theorem fill_ok (s : List (I × Bool)) (l : s.length≤3) (x : I → Bool) :
    (∃ p,adjoin x (fill s p).1=(fill s p).2) ↔ ∃ a∈s,x a.1=a.2 := by
  have one : ∀ P : Place → Prop,(∃ p,P p) ↔ P .a ∨ P .b ∨ P .c := by
    intro P
    constructor
    · rintro ⟨p,h⟩
      cases p
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    · intro h
      rcases h with h|h|h
      · exact ⟨.a,h⟩
      · exact ⟨.b,h⟩
      · exact ⟨.c,h⟩
  rw [one]
  rcases s with _|⟨a,_|⟨b,_|⟨c,_|⟨d,t⟩⟩⟩⟩
  · simp [fill,adjoin]
  · simp [fill,adjoin,lift]
  · simp [fill,adjoin,lift]
  · simp [fill,adjoin,lift]
  · simp at l

namespace CNF
variable (F : CNF I J)

def Satisfied (x : I → Bool) := ∀ j,∃ a∈F.row j,x a.1=a.2

def check (x : I → Bool) : Bool :=
  F.clauses.seq.all (fun j => (F.row j).any (fun a => decide (x a.1=a.2)))

theorem check_ok (x : I → Bool) : F.check x=true ↔ F.Satisfied x := by
  simp [check,List.all_eq_true,List.any_eq_true,F.clauses.every,Satisfied]

def triple : Triple (Option I) (Option J) where
  atoms := optional F.atoms
  clauses := optional F.clauses
  lit
    | none,_ => (none,true)
    | some j,p => fill (F.row j) p

theorem sizes :
    n F.triple=F.atoms.seq.length+1 ∧ m F.triple=F.clauses.seq.length+1 := by
  simp [n,m,triple,optional_size]

theorem forward (x : I → Bool) (h : F.Satisfied x) :
    Satisfies F.triple (adjoin x) ∧ read (adjoin x)=x := by
  refine ⟨?_,rfl⟩
  rintro (_|j)
  · exact ⟨.a,rfl⟩
  exact (fill_ok _ (F.three j) x).mpr (h j)

theorem backward (w : Option I → Bool) (h : Satisfies F.triple w) :
    F.Satisfied (read w) ∧ adjoin (read w)=w := by
  obtain ⟨p,e⟩ := h none
  change w none=true at e
  have a : adjoin (read w)=w := by
    funext i
    cases i
    · exact e.symm
    · rfl
  refine ⟨?_,a⟩
  intro j
  apply (fill_ok _ (F.three j) _).mp
  rw [a]
  exact h (some j)

variable [DecidableEq I]

def number := ((allBits F.atoms).seq.filter F.check).length

theorem card : Card F.Satisfied F.number := by
  refine ⟨_,apart_keep (allBits F.atoms).clean F.check,?_,rfl⟩
  intro x
  simp [List.mem_filter,(allBits F.atoms).every,F.check_ok]

theorem parsimonious : F.number=satCount F.triple :=
  (transfer F.card adjoin read F.forward F.backward).unique (sat_card F.triple)

#print axioms sizes
#print axioms forward
#print axioms backward
#print axioms parsimonious
end CNF
end MDFlow.Short
