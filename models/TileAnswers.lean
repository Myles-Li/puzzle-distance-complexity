-- SPDX-License-Identifier: MIT
-- 非适应 SAT 查询。每个回答拥有独立见证，声明真必须给证，声明假无需给证。
import TileDP
namespace TileNet.Answers
open PuzzleLogic AIG DirectedTRVB SwitchCost
variable {m a : Nat}

abbrev Input (m a : Nat) := Option (Sum (Fin m) (Fin m × Fin a))
def select (a : Nat) (i : Fin m) : Input m a := some (.inl i)
def entry (i : Fin m) (j : Fin a) : Input m a := some (.inr (i,j))
theorem separate (m a : Nat) : Marked.Injective (select (m:=m) a) := by
  intro i j e
  simpa [select] using e

def replies (x : Input m a → Bool) (i : Fin m) := x (select a i)
def fill (b : Bool) (y : Bits m) (w : Fin m → Bits a) : Input m a → Bool
  | none => b
  | some (.inl i) => y i
  | some (.inr (i,j)) => w i j

variable (q : Fin m → Form (Fin a)) (g : Form (Fin m))

def question (i : Fin m) : Form (Input m a) :=
  .op (fun b t => !b || t) (.atom (select a i)) ((q i).rename (entry i))

def circuitForm : Form (Input m a) :=
  Form.yes (Form.either (.atom none) (g.rename (select a))) (Form.each (question q))

def Accept (x : Input m a → Bool) :=
  (x none=true ∨ sat g (replies x)) ∧
    ∀ i, replies x i=true → sat (q i) (fun j => x (entry i j))

theorem equiv (x : Input m a → Bool) :
    sat (circuitForm q g) x ↔ Accept q g x := by
  unfold sat circuitForm
  simp only [Form.eval_yes,Form.eval_either,Form.eval_atom,Form.rename_eval,Bool.and_eq_true,
    Bool.or_eq_true,Form.each_eval]
  apply and_congr Iff.rfl
  constructor
  · intro h i y
    have t := h i
    change x (select a i)=true at y
    simpa [question,Form.eval,y,Form.rename_eval,sat] using t
  intro ok i
  have p := ok i
  cases e : x (select a i)
  · simp [question,Form.eval,e]
  simpa [question,Form.eval,e,Form.rename_eval,sat] using p e

def budget (m k l : Nat) := m*(k+3)+l+4

theorem formula_size {k : Nat} (h : ∀ i,(q i).size≤k) :
    (circuitForm q g).size≤budget m k g.size := by
  have e := Form.each_size (k:=k+2) (question q) (fun i => by
    simp [question,Form.size]
    have t := h i
    omega)
  simp only [circuitForm,Form.yes,Form.either,Form.size,Form.rename_size,budget]
  rw [show k+2+1=k+3 by omega] at e
  omega

def Honest (y : Bits m) := ∀ i, y i=true ↔ ∃ t, sat (q i) t

theorem truth : ∃ y, Honest q y := by
  let _ := Classical.propDecidable
  exact ⟨fun i => decide (∃ t, sat (q i) t),fun i => decide_eq_true_iff _⟩

theorem complete {y : Bits m} (h : Honest q y) {b : Bool} (allowed : b=true ∨ sat g y) :
    ∃ x, Accept q g x ∧ x none=b ∧ replies x=y := by
  have one (i : Fin m) : ∃ t, y i=true → sat (q i) t := by
    by_cases on' : y i=true
    · obtain ⟨t,w⟩ := (h i).mp on'
      exact ⟨t,fun _ => w⟩
    exact ⟨fun _ => false,fun e => False.elim (on' e)⟩
  exact ⟨fill b y (fun i => Classical.choose (one i)),⟨allowed,fun i => Classical.choose_spec (one i)⟩,
    rfl,rfl⟩

def ready : Input m a → Bool := fill true (zeros m) (fun _ => zeros a)
theorem startup : Accept q g ready :=
  ⟨.inl rfl,fun i h => by contradiction⟩

#print axioms equiv
#print axioms formula_size
#print axioms complete
#print axioms startup
end TileNet.Answers


