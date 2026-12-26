-- SPDX-License-Identifier: MIT
-- 正负文字拆成一对早晚变量。保底门早开时迫使这对变量互补，晚开时可显式全解。
import MDFLogic
namespace MDFlow
open DirectedTRVB

structure Triple (I J : Type) where
  atoms : Enum I
  clauses : Enum J
  lit : J → Place → I × Bool

abbrev Pivot (I : Type) := Option (I × Bool)
abbrev Test (I J : Type) := Sum J (I × Bool)
abbrev Control (I J : Type) := Gate (Pivot I) (Test I J)

namespace Triple
variable {I J : Type} (F : Triple I J)

def Sat : Prop := ∃ f : I → Bool, ∀ j, ∃ p, f (F.lit j p).1=(F.lit j p).2

def vertex : Test I J → Place → Pivot I
  | .inl j,p => some (F.lit j p)
  | .inr (i,_),.a => some (i,false)
  | .inr (i,_),.b => some (i,true)
  | .inr (i,false),.c => some (i,true)
  | .inr (_,true),.c => none

def polarity : Test I J → Bool
  | .inl _ => false
  | .inr (_,b) => b

def schema : Schema (Pivot I) (Test I J) where
  vars := optional (double F.atoms)
  tests := union F.clauses (double F.atoms)
  guard := none
  atSite := F.vertex
  neg := polarity

def manual (f : I → Bool) : Pivot I → Bool
  | none => false
  | some (i,b) => !(decide (f i=b))

theorem encode (h : F.Sat) : F.schema.Feasible false := by
  obtain ⟨f,h⟩ := h
  refine ⟨manual f,rfl,?_⟩
  intro c
  cases c with
  | inl j =>
    obtain ⟨p,e⟩ := h j
    exact ⟨p,by simp [schema,vertex,polarity,manual,e]⟩
  | inr q =>
    obtain ⟨i,b⟩ := q
    cases b <;> cases e : f i
    · exact ⟨.a,by simp [schema,vertex,polarity,manual,e]⟩
    · exact ⟨.b,by simp [schema,vertex,polarity,manual,e]⟩
    · exact ⟨.b,by simp [schema,vertex,polarity,manual,e]⟩
    · exact ⟨.a,by simp [schema,vertex,polarity,manual,e]⟩

theorem decode (h : F.schema.Feasible false) : F.Sat := by
  obtain ⟨v,g,h⟩ := h
  change v none=false at g
  have opposite : ∀ i, v (some (i,false))=(!v (some (i,true))) := by
    intro i
    obtain ⟨p,u⟩ := h (.inr (i,false))
    obtain ⟨q,w⟩ := h (.inr (i,true))
    cases p <;> cases q <;>
      simp [schema,vertex,polarity,g] at u w <;> simp_all
  refine ⟨fun i => !v (some (i,true)),?_⟩
  intro j
  obtain ⟨p,e⟩ := h (.inl j)
  change v (some (F.lit j p))=false at e
  refine ⟨p,?_⟩
  cases z : F.lit j p with
  | mk i b => cases b <;> simp_all

def safe : Pivot I → Bool
  | none => true
  | some _ => false

def witness : Test I J → Place
  | .inr (_,true) => .c
  | _ => .a

theorem safety (c : Test I J) : safe (F.schema.atSite c (witness c))=F.schema.neg c := by
  cases c with
  | inl _ => simp [schema,vertex,witness,safe,polarity]
  | inr q => obtain ⟨i,b⟩ := q; cases b <;> rfl

def fallback : Control I J → Bool := Schema.modes safe witness

variable [DecidableEq I] [DecidableEq J]
def net : Net (Control I J) (Test I J) := F.schema.net
def trace := F.schema.word fallback

theorem equivalent : Possible F.net false ↔ F.Sat :=
  (F.schema.possible false).trans ⟨F.decode,F.encode⟩

theorem backup : Valid F.net fallback F.trace ∧ fallback F.net.guard=true :=
  ⟨F.schema.solution safe witness F.safety,rfl⟩

#print axioms equivalent
#print axioms backup
end Triple
end MDFlow
