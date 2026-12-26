-- SPDX-License-Identifier: MIT
-- 每门三条三槽子句，重复文字补齐二元和一元子句，另加一条输出要求。
import MDFBoolean
namespace MDFlow.Boolean
open MDFlow.Bip MDFlow.Bip.Source

abbrev Row (q : Nat) := Option (Fin q × Place)
variable {I : Type} {q : Nat}

def clause (j : Fin q) : Rule I q → Place → Place → Token (Signal I q)
  | .fixed b,_,_ => (.inr j,b)
  | .nand x _,.a,.a => (x,false)
  | .nand _ y,.a,.b => (y,false)
  | .nand _ _,.a,.c => (.inr j,false)
  | .nand x _,.b,.a => (x,true)
  | .nand _ y,.c,.a => (y,true)
  | .nand _ _,_,_ => (.inr j,true)

theorem all_places (p : Place → Prop) : (∀ i,p i) ↔ p .a ∧ p .b ∧ p .c := by
  constructor
  · exact fun h => ⟨h .a,h .b,h .c⟩
  · rintro ⟨a,b,c⟩ i
    cases i <;> assumption

theorem some_place (p : Place → Prop) : (∃ i,p i) ↔ p .a ∨ p .b ∨ p .c := by
  constructor
  · rintro ⟨i,h⟩
    cases i
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (a|b|c)
    · exact ⟨.a,a⟩
    · exact ⟨.b,b⟩
    · exact ⟨.c,c⟩

theorem clause_ok (j : Fin q) (r : Rule I q) (w : Signal I q → Bool) :
    (∀ a, ∃ p,w (clause j r a p).1=(clause j r a p).2) ↔ w (.inr j)=r.run w := by
  rw [all_places]
  cases r with
  | fixed b => simp [some_place,clause,Rule.run]
  | nand x y =>
    simp only [some_place,clause,Rule.run]
    cases w x <;> cases w y <;> cases w (.inr j) <;> decide

namespace Circuit
variable (C : Circuit I q)

def lit : Row q → Place → Token (Signal I q)
  | none,_ => (C.target,true)
  | some (j,a),p => clause j (C.gates j) a p

def triple : Triple (Signal I q) (Row q) :=
  ⟨union C.inputs (finite q),optional (pairs (finite q) places),C.lit⟩

theorem sizes :
    n C.triple=C.inputs.seq.length+q ∧ m C.triple=3*q+1 := by
  simp only [n,m,triple,union_size,optional_size,pairs_len,finite_size]
  exact ⟨trivial,rfl⟩

theorem clauses (w : Signal I q → Bool) :
    Satisfies C.triple w ↔ C.stable w ∧ w C.target=true := by
  constructor
  · intro h
    obtain ⟨_,k⟩ := h none
    exact ⟨fun j => (clause_ok j (C.gates j) w).mp (fun a => h (some (j,a))),k⟩
  · rintro ⟨s,t⟩ (_|⟨j,a⟩)
    · exact ⟨.a,t⟩
    · exact (clause_ok j (C.gates j) w).mpr (s j) a

#print axioms sizes
#print axioms clauses
end Circuit
end MDFlow.Boolean
