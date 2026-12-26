-- SPDX-License-Identifier: MIT
import HammingResults

/-! 有共享线的输入电路到普通公式。
    bind 在已有输入上求一个子式，将值储存在一个新位置，允许以后多处引用。
    展平后每根共享线恰引入一个存在变量和一个等式，赋值由原输入唯一确定。 -/
namespace PuzzleLogic
open SwitchCost Form
variable {I J : Type} {s n a : Nat}

inductive Logic : Type → Type 1 where
  | out {I : Type} (f : Form I) : Logic I
  | bind {I : Type} (f : Form I) (tail : Logic (Option I)) : Logic I

namespace Logic

def wireCount : {I : Type} → Logic I → Nat
  | _,.out _ => 0
  | _,.bind _ t => t.wireCount+1

def treeCost : {I : Type} → Logic I → Nat
  | _,.out f => f.size
  | _,.bind f t => f.size+t.treeCost

def put (x : I → Bool) (b : Bool) : Option I → Bool
  | none => b
  | some i => x i

def run : {I : Type} → Logic I → (I → Bool) → Bool
  | _,.out f,x => eval x f
  | _,.bind f t,x => run t (put x (eval x f))

def wires : {I : Type} → (c : Logic I) → (I → Bool) → Bits c.wireCount
  | _,.out _,_ => zeros 0
  | _,.bind f t,x => pushVec (eval x f) (wires t (put x (eval x f)))

def shift : Sum (Option I) (Fin n) → Sum I (Fin (n+1))
  | .inl none => .inr 0
  | .inl (some i) => .inl i
  | .inr j => .inr j.succ

def flat : {I : Type} → (c : Logic I) → Form (Sum I (Fin c.wireCount))
  | _,.out f => f.rename .inl
  | _,.bind f t =>
    yes (equal (atom (.inr (0 : Fin (t.wireCount+1)))) (f.rename .inl)) (t.flat.rename shift)

theorem flat_size (c : Logic I) : c.flat.size=c.treeCost+3*c.wireCount := by
  induction c with
  | out f => simp [treeCost,wireCount,flat]
  | bind f t ih =>
    simp only [flat,yes,equal,Form.size,rename_size,treeCost,wireCount,ih]
    omega

theorem headGood (f : Form I) (t : Logic (Option I)) (x : I → Bool)
    (z : Bits (t.wireCount+1)) :
    eval (labels x z) (flat (.bind f t))=true ↔
      z 0=eval x f ∧ eval (labels (put x (eval x f)) (restVec z)) t.flat=true := by
  have e : (fun i => labels x z (shift i))=
      labels (put x (z 0)) (restVec z) := by
    funext i
    cases i with
    | inl i => cases i <;> rfl
    | inr i => rfl
  simp only [flat,eval_yes,eval_equal,eval_atom,rightVal,rename_eval,e,leftVal,
    Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun h => ⟨h.1,by simpa only [h.1] using h.2⟩,
         fun h => ⟨h.1,by simpa only [h.1] using h.2⟩⟩

theorem flat_eval (c : Logic I) (x : I → Bool) (z : Bits c.wireCount) :
    eval (labels x z) c.flat=true ↔ c.run x=true ∧ z=c.wires x := by
  induction c with
  | out f =>
    have h : z=zeros 0 := funext fun i => Fin.elim0 i
    simp only [flat,rename_eval,leftVal,run,wires,h,and_true]
  | bind f t ih =>
    rw [headGood,ih,run,wires]
    constructor
    · rintro ⟨a,h,u⟩
      exact ⟨h,by rw [←u,←a,join_rest]⟩
    rintro ⟨h,rfl⟩
    simp [h]

def regroup : Sum (Sum (Fin s) (Fin a)) (Fin n) → Sum (Fin s) (Fin (a+n))
  | .inl (.inl i) => .inl i
  | .inl (.inr i) => .inr (leftIdx n i)
  | .inr j => .inr (rightIdx a j)

def formula (c : Logic (Sum (Fin s) (Fin a))) : Statement s (Fin (a+c.wireCount)) :=
  c.flat.rename regroup

def admits (c : Logic (Sum (Fin s) (Fin a))) (q : Bits s) (y : Bits a) :=
  c.run (labels q y)=true

theorem formula_eval (c : Logic (Sum (Fin s) (Fin a))) (q : Bits s)
    (z : Bits (a+c.wireCount)) :
    Holds c.formula q z ↔ c.admits q (headPart a c.wireCount z) ∧
      tailPart a c.wireCount z=c.wires (labels q (headPart a c.wireCount z)) := by
  rw [Holds,formula,rename_eval]
  have same : (fun i => labels q z (regroup i)) =
      labels (labels q (headPart a c.wireCount z)) (tailPart a c.wireCount z) := by
    funext i
    cases i with
    | inl i => cases i <;> rfl
    | inr i => rfl
  rw [same,flat_eval]
  rfl

def toFormula (c : Logic (Sum (Fin s) (Fin a))) :
    Change c.admits (Holds c.formula) where
  expand q y := cat y (c.wires (labels q y))
  project _ z := headPart a c.wireCount z
  good q y h := by rw [formula_eval,cat_head,cat_tail]; exact ⟨h,rfl⟩
  sound q z h := ((formula_eval c q z).mp h).1

theorem formula_size (c : Logic (Sum (Fin s) (Fin a))) :
    c.formula.size=c.treeCost+3*c.wireCount := by
  rw [formula,rename_size,flat_size]

end Logic

def Builder.forCircuit (bld : Builder) (c : Logic (Sum (Fin s) (Fin a)))
    (h : Feasible c.admits) : (bld.output c.formula).Program c.admits :=
  bld.realize c.toFormula h

theorem Builder.circuitDistance (bld : Builder) (c : Logic (Sum (Fin s) (Fin a)))
    (h : Feasible c.admits) (z : Bits s) (j : Nat) :
    let d := bld.output c.formula
    Exact d.rule (d.board z) (d.base+2*j) ↔ Nearest c.admits z j :=
  ((bld.forCircuit c h).embed.ordinary h).exact h z j

theorem Builder.circuitWitness (bld : Builder) (c : Logic (Sum (Fin s) (Fin a)))
    (h : Feasible c.admits) (z : Bits s) :
    let d := bld.output c.formula
    ∀ w, Optimal d.rule (d.board z) w →
      let t := (bld.forCircuit c h).decode z w
      c.admits t.1 t.2 ∧ w.length=d.base+2*SwitchCost.distance z t.1 ∧
        ∀ q y, c.admits q y → SwitchCost.distance z t.1≤SwitchCost.distance z q := by
  intro d w opt
  exact ((bld.forCircuit c h).ordinary h).decodeOptimal h opt

#print axioms Logic.flat_size
#print axioms Logic.flat_eval
#print axioms Logic.toFormula
#print axioms Logic.formula_size
#print axioms Builder.circuitDistance
#print axioms Builder.circuitWitness
end PuzzleLogic
