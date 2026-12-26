-- SPDX-License-Identifier: MIT
-- 直接把每个原子选择和每条三文字子句写成一组。满足文字与左部顶点同名。
import MDFFibers
namespace MDFlow.Bip.Source
open DirectedTRVB
variable {I J : Type} (F : Triple I J)

abbrev Token (I : Type) := I × Bool
abbrev Group (I J : Type) := Sum I J
abbrev Slot (I J : Type) := Sum (Token I) (J × Place)

def n := F.atoms.seq.length
def m := F.clauses.seq.length
def δ := 2*n F+1
def base := 2^δ F

def places : Enum Place where
  seq := [.a,.b,.c]
  every := by intro i;cases i <;> simp
  clean := by simp [Apart]

def tokens := double F.atoms
def groups := union F.atoms F.clauses
def slots := union (tokens F) (pairs F.clauses places)

def name : Slot I J → Group I J
  | .inl (i,_) => .inl i
  | .inr (j,_) => .inr j

def value : Slot I J → Token I
  | .inl x => x
  | .inr (j,p) => F.lit j p

def Covers (s : Token I → Bool) :=
  (∀ i,s (i,false)=true ∨ s (i,true)=true) ∧
  (∀ j, ∃ p,s (F.lit j p)=true)

def Satisfies (f : I → Bool) :=
  ∀ j, ∃ p, f (F.lit j p).1=(F.lit j p).2

def choose (f : I → Bool) (x : Token I) := decide (f x.1=x.2)
def decode (s : Token I → Bool) (i : I) := s (i,true)

theorem decode_choose (f : I → Bool) : decode (choose f)=f := by
  funext i
  simp [decode,choose]

theorem satisfied (f : I → Bool) : Covers F (choose f) ↔ Satisfies F f := by
  unfold Covers Satisfies
  constructor
  · rintro ⟨_,g⟩ j
    obtain ⟨p,h⟩ := g j
    exact ⟨p,of_decide_eq_true h⟩
  intro h
  constructor
  · intro i
    cases u : f i <;> simp [choose,u]
  · intro j
    obtain ⟨p,e⟩ := h j
    exact ⟨p,decide_eq_true e⟩

variable [DecidableEq I] [DecidableEq J]

def missing (s : Token I → Bool) (c : Group I J) :=
  !((slots F).seq.any (fun p => decide (name p=c) && s (value F p)))

theorem hit (s : Token I → Bool) (c : Group I J) :
    missing F s c=false ↔ ∃ p,name p=c ∧ s (value F p)=true := by
  simp [missing,List.any_eq_true,(slots F).every]

theorem full (s : Token I → Bool) :
    pop (groups F).seq (missing F s)=0 ↔ Covers F s := by
  rw [pop_zero]
  constructor
  · intro h
    constructor
    · intro i
      obtain ⟨p,a,t⟩ := (hit F s _).mp (h (.inl i))
      rcases p with (⟨x,b⟩|⟨j,k⟩)
      · change Sum.inl x=Sum.inl i at a
        cases Sum.inl.inj a
        cases b with
        | false => exact .inl t
        | true => exact .inr t
      contradiction
    · intro j
      obtain ⟨p,a,t⟩ := (hit F s _).mp (h (.inr j))
      rcases p with (⟨x,b⟩|⟨k,u⟩)
      · contradiction
      change Sum.inr k=Sum.inr j at a
      cases Sum.inr.inj a
      exact ⟨u,t⟩
  rintro ⟨v,w⟩ c
  apply (hit F s c).mpr
  cases c with
  | inl i =>
    rcases v i with l|r
    · exact ⟨.inl (i,false),rfl,l⟩
    · exact ⟨.inl (i,true),rfl,r⟩
  | inr j =>
    obtain ⟨p,h⟩ := w j
    exact ⟨.inr (j,p),rfl,h⟩

#print axioms full
end MDFlow.Bip.Source
