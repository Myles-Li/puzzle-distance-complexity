-- SPDX-License-Identifier: MIT
import MDBViaCircuit
/-!
声明首原子等于输出的反值。每个输入恰好对应一份满足赋值，
同时允许从首原子读出电路的结果。
-/
namespace MDBudget.Ballot
open MDFlow.Boolean MDFlow.Bip MDFlow.Bip.Source
open MDFlow (Place)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 5000
variable {I : Type} {q : Nat} (D : Circuit I q)

abbrev V (I : Type) (q : Nat) := Option (Signal I q)
abbrev R (q : Nat) := Option (Row q)

def lift (a : Token (Signal I q)) : Token (V I q) := (some a.1,a.2)

def test (z : Signal I q) (b : Bool) : Place → Token (V I q)
  | .a => (none,b)
  | _ => (some z,b)

def lit : R q → Place → Token (V I q)
  | none,p => test D.target true p
  | some none,p => test D.target false p
  | some (some j),p => lift (D.lit (some j) p)

def form : MDFlow.Triple (V I q) (R q) :=
  ⟨MDFlow.optional D.triple.atoms,MDFlow.optional D.triple.clauses,lit D⟩

def w (z : V I q → Bool) (s : Signal I q) := z (some s)
def read (z : V I q → Bool) : I → Bool := Circuit.read (w z)
def record (x : I → Bool) : V I q → Bool
  | none => !(D.accepts x)
  | some s => D.eval x s

theorem sizes : n (form D)=D.inputs.seq.length+q+1 ∧ m (form D)=3*q+2 := by
  have s := D.sizes
  simp only [n,m,form,MDFlow.optional_size]
  exact ⟨congrArg Nat.succ s.1,congrArg Nat.succ s.2⟩

theorem pair (a b : Bool) :
    ((a=true ∨ b=true ∨ b=true) ∧ (a=false ∨ b=false ∨ b=false)) ↔ a=(!b) := by
  cases a <;> cases b <;> decide

theorem stable (z : V I q → Bool) :
    Satisfies (form D) z ↔ z none=(!(w z D.target)) ∧ D.stable (w z) := by
  constructor
  · intro p
    have a := (some_place _).mp (p none)
    have b := (some_place _).mp (p (some none))
    refine ⟨(pair _ _).mp ⟨a,b⟩,?_⟩
    intro j
    exact (clause_ok j (D.gates j) (w z)).mp (fun u => p (some (some (j,u))))
  rintro ⟨a,b⟩ (_|(_|⟨j,u⟩))
  · exact (some_place _).mpr ((pair _ _).mpr a).1
  · exact (some_place _).mpr ((pair _ _).mpr a).2
  exact (clause_ok j (D.gates j) (w z)).mpr (b j) u

variable (h : D.Ordered)
theorem forward (x : I → Bool) : Satisfies (form D) (record D x) ∧ read (record D x)=x :=
  ⟨(stable D _).mpr ⟨rfl,D.sound h x⟩,D.read_eval x⟩

theorem backward (z : V I q → Bool) (p : Satisfies (form D) z) :
    record D (read z)=z := by
  obtain ⟨a,b⟩ := (stable D z).mp p
  have t : D.eval (read z)=w z := D.inverse h b
  funext i
  cases i with
  | none => rw [record,Circuit.accepts,t,a]
  | some i => rw [record,t];rfl

variable [DecidableEq I]
theorem inputs : Card (fun _ : I → Bool => True) (2^D.inputs.seq.length) :=
  ⟨(allBits D.inputs).seq,(allBits D.inputs).clean,
      fun _ => iff_of_true ((allBits D.inputs).every _) trivial,bits_len D.inputs.seq⟩

theorem total : Card (Satisfies (form D)) (2^D.inputs.seq.length) :=
  transfer (inputs D) (record D) read (fun x _ => forward D h x)
    (fun z u => ⟨trivial,backward D h z u⟩)

#print axioms total
#print axioms backward
end MDBudget.Ballot
