-- SPDX-License-Identifier: MIT
-- 稀疏变量名按首次出现重新编号。所有变量标识只用等值比较，电路规模与最大变量名无关。
import TileQuartic
namespace TileNet.Formula
open PuzzleLogic DirectedTRVB AIG
variable {I : Type} [DecidableEq I]

def variables : Form I → List I
  | .lit _ => []
  | .atom i => [i]
  | .op _ x y => variables x ++ variables y

theorem length (q : Form I) : (variables q).length≤q.size := by
  induction q with
  | lit _ => exact Nat.zero_le _
  | atom _ => exact Nat.le_refl _
  | op _ _ _ left right =>
    rw [variables,List.length_append,Form.size]
    omega

def entry (x : I) : (s : List I) → Fin (s.length+1)
  | [] => 0
  | i::xs => if x=i then 0 else (entry x xs).succ

def fill (a : I → Bool) (s : List I) (i : Fin (s.length+1)) :=
  match s.get? i.val with
  | some x => a x
  | none => false

theorem get (x : I) (s : List I) (h : x∈s) :
    s.get? (entry x s).val=some x := by
  induction s with
  | nil => contradiction
  | cons i xs ih =>
    by_cases eq : x=i
    · subst i
      simp [entry]
    rw [entry,if_neg eq]
    exact ih ((List.mem_cons.mp h).resolve_left eq)

theorem fill_ok (x : I) (s : List I) (h : x∈s) (a : I → Bool) :
    fill a s (entry x s)=a x := by rw [fill,get x s h]

theorem on_vars (q : Form I) (x y : I → Bool) (eq : ∀ i, i∈variables q → x i=y i) :
    q.eval x=q.eval y := by
  induction q with
  | lit _ => rfl
  | atom i => exact eq i (by simp [variables])
  | op t a b l r =>
    rw [Form.eval,Form.eval,l (fun i h => eq i (List.mem_append_of_mem_left _ h)),
      r (fun i h => eq i (List.mem_append_of_mem_right _ h))]

variable (q : Form I)

abbrev vars := Fin ((variables q).length+1)
def compact : Form (vars q) := q.rename (fun i => entry i (variables q))
def chip := Chip.compile 0 (compact q)
def keys : Enum (vars q) := enumFin _
instance gateEq : DecidableEq (chip q).G := (chip q).eqGate

theorem inputs : (keys q).seq.length+1≤q.size+2 := by
  simp only [keys,enumFin,indices_length]
  have h := length q
  omega

theorem gates : (chip q).gates.seq.length≤4*q.size := by
  have h := (Chip.compile_cost 0 (compact q)).1
  rw [compact,Form.rename_size] at h
  exact h

theorem accepts : (∃ x, eval (chip q).schedule x=true) ↔ (∃ y, sat q y) := by
  constructor
  · rintro ⟨x,h⟩
    rw [chip,Chip.compile_eval,compact,Form.rename_eval] at h
    exact ⟨_,h⟩
  rintro ⟨y,h⟩
  refine ⟨fill y (variables q),?_⟩
  rw [chip,Chip.compile_eval,compact,Form.rename_eval]
  exact (on_vars q _ y (fun i t => fill_ok _ _ t _)).trans h

def rows := FormulaCompile.option (keys q)
def columns := FormulaCompile.option (chip q).gates

abbrev Layout :=
  AIG.Frame.Blueprint (Guard.circuit (chip q).net) (rows q) (columns q) none

theorem terminals : ports (rows q) (columns q) ≤ 66+159*q.size := by
  have u := inputs q
  have v := gates q
  simp only [ports,rows,columns,FormulaCompile.option,List.length_cons,List.length_map]
  omega

#print axioms inputs
#print axioms gates
#print axioms accepts
#print axioms terminals
end TileNet.Formula
