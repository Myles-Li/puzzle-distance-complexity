-- SPDX-License-Identifier: MIT
import HammingChip

/-! Form → AIG.Circuit 的确定性输出、真值等价、输入与门的无重复枚举及数量界。 -/
namespace PuzzleLogic
open SwitchCost DirectedTRVB
variable {I : Type} {s a : Nat}

namespace Chip
open AIG FormulaCompile

structure UnitNet (I : Type) where
  G : Type
  eqGate : DecidableEq G
  gates : Enum G
  net : Circuit I G
  schedule : Layers net

def oneNet (ref : I) (out : Bit I Unit) : Circuit I Unit :=
  ⟨fun _ => (.inl ref,false),fun _ => (.inl ref,true),out⟩

def leaf (ref : I) (out : Bit I Unit) : UnitNet I where
  G := Unit
  eqGate := inferInstance
  gates := ⟨[()],fun _ => by simp,by simp [Apart]⟩
  net := oneNet ref out
  schedule := ⟨fun _ => 0,1,fun _ => Nat.zero_lt_succ _,
    fun _ => Nat.le_refl _,fun _ => Nat.le_refl _⟩

def binary (ref : I) (t : Bool → Bool → Bool) (a b : UnitNet I) : UnitNet I where
  G := Nodes a.G b.G
  eqGate := by
    letI := a.eqGate
    letI := b.eqGate
    infer_instance
  gates := FormulaCompile.sum localEnum (FormulaCompile.sum a.gates b.gates)
  net := join ref t a.net b.net
  schedule := layers ref t a.schedule b.schedule

def compile (ref : I) : Form I → UnitNet I
  | .lit b => leaf ref (.inr (),b)
  | .atom i => leaf ref (.inl i,false)
  | .op t l r => binary ref t (compile ref l) (compile ref r)

theorem eval_leaf (ref : I) (b : Bool) (x : I → Bool) :
    eval (leaf ref (.inr (),b)).schedule x=b := by
  let c := (leaf ref (.inr (),b)).schedule
  have h := computes c x ()
  change assignment c x (.inr ())=(x ref && !x ref) at h
  have t : (x ref && !x ref)=false := by cases x ref <;> rfl
  change (if b then !assignment c x (.inr ()) else assignment c x (.inr ()))=b
  rw [h,t]; cases b <;> rfl

theorem compile_eval (ref : I) (f : Form I) (x : I → Bool) :
    eval (compile ref f).schedule x=f.eval x := by
  induction f with
  | lit b => exact eval_leaf ref b x
  | atom i => rfl
  | op t l r p q =>
    change eval (layers ref t (compile ref l).schedule (compile ref r).schedule) x=_
    rw [eval_join,p,q]; rfl

theorem binary_cost (ref : I) (t : Bool → Bool → Bool) (u v : UnitNet I) :
    (binary ref t u v).gates.seq.length = 4+(u.gates.seq.length+v.gates.seq.length) ∧
    (binary ref t u v).schedule.depth=u.schedule.depth+v.schedule.depth+3 := by
  refine ⟨?_,rfl⟩
  change (FormulaCompile.sum localEnum (FormulaCompile.sum u.gates v.gates)).seq.length=_
  simp only [FormulaCompile.sum,List.length_append,List.length_map]
  rfl

theorem compile_cost (ref : I) (f : Form I) :
    (compile ref f).gates.seq.length≤4*f.size ∧
      (compile ref f).schedule.depth≤(compile ref f).gates.seq.length := by
  induction f with
  | lit b => exact ⟨show 1≤4 by decide,Nat.le_refl _⟩
  | atom i => exact ⟨show 1≤4 by decide,Nat.le_refl _⟩
  | op t l r p q =>
    rw [compile,Form.size,(binary_cost _ _ _ _).1,(binary_cost _ _ _ _).2]
    omega

end Chip

/-- 新增 none 位将来选择根方向。源公式不使用它，故两个方向总代价相同。 -/
abbrev Raw (s a : Nat) := Option (Sum (Fin s) (Fin a))
def rawInput (i : Bool) (q : Bits s) (y : Bits a) : Raw s a → Bool :=
  Logic.put (labels q y) i

def rawQuery (x : Raw s a → Bool) : Bits s := fun i => x (some (.inl i))
def rawProof (x : Raw s a → Bool) : Bits a := fun j => x (some (.inr j))
def rawPin (a : Nat) (i : Fin s) : Raw s a := some (.inl i)

theorem raw_restores (x : Raw s a → Bool) :
    rawInput (x none) (rawQuery x) (rawProof x)=x := by
  funext i
  cases i with
  | none => rfl
  | some v => cases v <;> rfl

theorem raw_distinct (a : Nat) : Marked.Injective (rawPin (s:=s) a) := by
  intro i j e
  exact Sum.inl.inj (Option.some.inj e)

def rawLogic (f : Statement s (Fin a)) : Chip.UnitNet (Raw s a) :=
  Chip.compile none (f.rename some)

theorem raw_eval (f : Statement s (Fin a)) (x : Raw s a → Bool) :
    AIG.eval (rawLogic f).schedule x=true ↔ Holds f (rawQuery x) (rawProof x) := by
  rw [rawLogic,Chip.compile_eval,Form.rename_eval]
  have e : (fun i => x (some i))=labels (rawQuery x) (rawProof x) := by
    funext i
    cases i <;> rfl
  rw [e]; rfl

theorem raw_make (f : Statement s (Fin a)) (q : Bits s) (y : Bits a)
    (h : Holds f q y) (i : Bool) :
    AIG.eval (rawLogic f).schedule (rawInput i q y)=true :=
  (raw_eval f _).mpr h

theorem raw_cost (f : Statement s (Fin a)) :
    (rawLogic f).gates.seq.length≤4*f.size ∧
    (rawLogic f).schedule.depth≤(rawLogic f).gates.seq.length := by
  have h := Chip.compile_cost (none : Raw s a) (f.rename some)
  rwa [Form.rename_size] at h

theorem index_clean (s : Nat) : DirectedTRVB.Apart (indices s) := by
  have lift {A B : Type} (l : List A) (f : A → B) (inj : ∀ i j, f i=f j → i=j)
      (h : DirectedTRVB.Apart l) : DirectedTRVB.Apart (l.map f) := by
    induction l with
    | nil => trivial
    | cons x xs ih =>
      refine ⟨?_,ih h.2⟩
      intro m
      obtain ⟨z,t,e⟩ := List.mem_map.mp m
      exact h.1 ((inj _ _ e) ▸ t)
  induction s with
  | zero => trivial
  | succ s ih =>
    rw [indices]
    refine ⟨?_,lift _ _ (fun _ _ e => Fin.succ_inj.mp e) ih⟩
    intro m
    obtain ⟨z,_,e⟩ := List.mem_map.mp m
    exact Fin.succ_ne_zero z e

def enumFin (s : Nat) : Enum (Fin s) := ⟨indices s,in_indices,index_clean s⟩
def rawEnum (s a : Nat) : Enum (Raw s a) :=
  FormulaCompile.option (FormulaCompile.sum (enumFin s) (enumFin a))

theorem raw_size (s a : Nat) : (rawEnum s a).seq.length=s+a+1 := by
  simp [rawEnum,FormulaCompile.option,FormulaCompile.sum,enumFin]

#print axioms Chip.compile_eval
#print axioms Chip.compile_cost
#print axioms raw_eval
#print axioms raw_make
#print axioms raw_cost
#print axioms raw_size
end PuzzleLogic
