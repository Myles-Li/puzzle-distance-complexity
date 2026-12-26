-- SPDX-License-Identifier: MIT
-- 从有序 NAND 电路的实表开始，以一次受承诺约束的真实滑块盘面查询结束。
-- 只把方盘尺寸和逐牌位置表送给查询，算法本身不调用指数级枚举器。
import MDFCircuitQuery
import MDBHonest
namespace MDBudget.FromCircuit
open MDFlow.Boolean
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
variable {I : Type} {q : Nat} [DecidableEq I]

def Valid (t : Table I q) := ∃ C : Circuit I q,t=encode C
theorem valid (C : Circuit I q) : Valid (encode C) := ⟨C,rfl⟩

theorem acceptable (t : Table I q) (h : Valid t) :
    MDBudget.Triple.Valid (compile t).val := by
  obtain ⟨C,rfl⟩ := h
  exact ⟨C.triple,(compile_ok C).1⟩

def request (A : Oracle.Ask) (t : Table I q) (h : Valid t) : Bill (List Bool) :=
  let f := compile t
  let y := Oracle.one A f.val (acceptable t h)
  ⟨y.val,f.time+y.time+1⟩

def totalCost (v q : Nat) := cap v q+Oracle.cost (v+q) (3*q+1)+1

theorem interchange (A : Oracle.Ask) {J : Type} [DecidableEq J]
    (f g : FromTriple.Formula I J) (x : MDBudget.Triple.Valid f)
    (y : MDBudget.Triple.Valid g) (e : f=g) :
    Oracle.one A f x=Oracle.one A g y := by
  subst g
  rfl

theorem count_circuit (A : Oracle.Ask) (ok : Oracle.Answers A) (C : Circuit I q)
    (o : C.Ordered) :
    let z := request A (encode C) (valid C)
    Binary.value z.val=C.number ∧ z.time≤totalCost C.inputs.seq.length q ∧
    z.val.length≤2*(C.inputs.seq.length+q)+1 := by
  obtain ⟨u,v⟩ := C.sizes
  obtain ⟨a,b⟩ := compile_ok C
  have w := Oracle.counted A ok C.triple
  dsimp only at w
  rw [u,v] at w
  dsimp only [request,totalCost]
  rw [interchange A _ _ (acceptable _ (valid C)) (MDBudget.Triple.valid C.triple) a,
      C.parsimonious o]
  exact ⟨w.1,Nat.succ_le_succ (Nat.add_le_add b w.2.1),w.2.2⟩

-- 查询承诺的可实现性单独给出。下界讨论只计查询外费用，内部枚举可以是指数级。
theorem concrete (C : Circuit I q) (o : C.Ordered) :
    Binary.value (request Oracle.honest (encode C) (valid C)).val=C.number :=
  (count_circuit Oracle.honest Oracle.answers_honest C o).1

#print axioms count_circuit
#print axioms concrete
end MDBudget.FromCircuit
