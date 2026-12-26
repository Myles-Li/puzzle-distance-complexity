-- SPDX-License-Identifier: MIT
-- 从 NAND 电路接受赋值数到一次最短解计数。右侧方向串基数给出真实查询语义。
import MDFBooleanTable
import MDFOracleTape
namespace MDBudget.FromCircuit
open MDFlow MDFlow.Boolean MDFlow.Bip MDFlow.Bip.Source
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
variable {I : Type} {q : Nat} [DecidableEq I] (C : Circuit I q)

def prepareCost (v q : Nat) := cap v q+FromTriple.cap (v+q) (3*q+1)+1

theorem prepare :
    (compile (encode C)).time+(FromTriple.build (compile (encode C)).val).time+1≤
      prepareCost C.inputs.seq.length q := by
  obtain ⟨a,b⟩ := compile_ok C
  obtain ⟨u,v⟩ := C.sizes
  have k := FromTriple.polynomial C.triple
  rw [u,v] at k
  rw [a,prepareCost]
  exact Nat.succ_le_succ (Nat.add_le_add b k)

-- 后处理可复用原公式。为使本接口单独运行也有界，这里把重编一次的费用计入。
def finish (t : Table I q) (answer : List Bool) :=
  (compile t).bind (fun f => Answer.decode f answer)

def finishCost (v q : Nat) := cap v q+Answer.cap (v+q)+1

theorem recover (h : C.Ordered) (xs : List Bool)
    (a : Binary.value xs=oracle C.triple) :
    Binary.value (finish (encode C) xs).val=C.number ∧
    (finish (encode C) xs).time≤finishCost C.inputs.seq.length q ∧
    (finish (encode C) xs).val.length≤2*(C.inputs.seq.length+q)+1 := by
  obtain ⟨u,_⟩ := C.sizes
  obtain ⟨f,g⟩ := compile_ok C
  obtain ⟨x,y,z⟩ := Answer.decode_ok C.triple xs a
  dsimp only [finish,Bill.bind,finishCost]
  rw [f,C.parsimonious h,←u]
  exact ⟨x,Nat.succ_le_succ (Nat.add_le_add g y),z⟩

theorem one_query (h : C.Ordered) :
    (compile (encode C)).val=FromTriple.encode C.triple ∧
    (compile (encode C)).time+(FromTriple.build (compile (encode C)).val).time+1≤
      prepareCost C.inputs.seq.length q ∧
    MDCalls.BIS.side (graph C.triple)=Source.order C.triple ∧
    MDCalls.BIS.Shortest (graph C.triple) (MDCalls.BIS.directions (graph C.triple) empty) ∧
    Card (MDCalls.BIS.Shortest (graph C.triple)) (Binary.value (Answer.tape C.triple)) ∧
    (Answer.tape C.triple).length=FromTriple.vertices (C.inputs.seq.length+q) (3*q+1) ∧
    Binary.value (finish (encode C) (Answer.tape C.triple)).val=C.number ∧
    (finish (encode C) (Answer.tape C.triple)).time≤finishCost C.inputs.seq.length q ∧
    (finish (encode C) (Answer.tape C.triple)).val.length≤2*(C.inputs.seq.length+q)+1 := by
  obtain ⟨u,v⟩ := C.sizes
  obtain ⟨x,y⟩ := Answer.tape_ok C.triple
  rw [u,v] at x
  refine ⟨(compile_ok C).1,prepare C,side_formula _,MDCalls.BIS.known _,
    ?_,x,recover C h _ y⟩
  rw [y]
  exact exact_words _

#print axioms prepare
#print axioms recover
#print axioms one_query
end MDBudget.FromCircuit
