-- SPDX-License-Identifier: MIT
-- 给定电路实表和按输入顺序排列的布尔值，产生全体信号真值表。
import MDFEvalScan
namespace MDBudget.FromCircuit
open MDFlow MDFlow.Boolean MDBudget.Input
variable {I : Type} {q : Nat} [DecidableEq I]
set_option maxHeartbeats 500000

def initial (q : Nat) (labels : List (I × Bool)) : Bill (Data I q) :=
  mapB (fun a => (Sum.inl a.1,a.2)) labels

def evaluate (t : Table I q) (labels : List (I × Bool)) : Bill (Data I q) :=
  (initial q labels).bind (fun xs => scanGates xs t.gates)

def evalCost (v q : Nat) := 2*v+(3*(v+q)+6)*q+3

variable (D : Circuit I q) (x : I → Bool)

theorem begin_ok :
    let a := initial q (D.inputs.seq.map (fun i => (i,x i)))
    a.val=bindings (D.eval x) (D.inputs.seq.map Sum.inl) ∧ a.time=2*D.inputs.seq.length+1 := by
  dsimp only [initial]
  rw [(map_ok _ _).1,(map_ok _ _).2,List.length_map]
  simp [bindings,List.map_map,Function.comp_def,Circuit.eval,Circuit.input]

theorem table_eval (h : D.Ordered) :
    let a := evaluate (encode D) (D.inputs.seq.map (fun i => (i,x i)))
    a.val=D.triple.atoms.seq.map (fun i => (i,D.eval x i)) ∧
    a.time≤evalCost D.inputs.seq.length q := by
  let xs := D.inputs.seq.map (Sum.inl : I → Signal I q)
  have p : ∀ s : Signal I q,visible 0 s → s∈xs := by
    rintro (i|j) e
    · exact List.mem_map.mpr ⟨i,D.inputs.every i,rfl⟩
    exact False.elim (Nat.not_lt_zero _ e)
  have a := scan_ok D x h (D.inputs.seq.length+q) xs (finite q).seq 0 p
    (inOrder q) (by simp [xs,finite_size])
  dsimp only at a
  rw [finite_size] at a
  dsimp only [evaluate,Bill.bind,encode,evalCost]
  rw [(begin_ok D x).1,(begin_ok D x).2]
  exact ⟨a.1,by dsimp only [xs] at a;omega⟩

#print axioms table_eval
end MDBudget.FromCircuit
