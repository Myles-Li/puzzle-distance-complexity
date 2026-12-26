-- SPDX-License-Identifier: MIT
import MDBGiven
import MDBCircuit
import MDFCircuitOracle
/-! 从按序写出的 NAND 门表开始。编译器输出完整编号盘和一条实际空格方向串。 -/
namespace MDBudget.PriorityBoard
open MDFlow.Boolean MDFlow.Bip MDJoin MDBudget.Match
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5500
variable {I J : Type} [DecidableEq I] [DecidableEq J] {q : Nat}

def route (withAnswer : Bool) (f : FromTriple.Formula I J) (ok : Triple.Valid f) :=
  if withAnswer then withKnown f ok else bare f ok

theorem congr_route (b : Bool) {f g : FromTriple.Formula I J}
    (a : Triple.Valid f) (c : Triple.Valid g) (e : f=g) :
    route b f a=route b g c := by
  subst g
  rfl

def actual (b : Bool) (t : FromCircuit.Table I q) (ok : FromCircuit.Valid t) :
    Bill Output.Result :=
  let x := FromCircuit.compile t
  let y := route b x.val (FromCircuit.acceptable t ok)
  ⟨y.val,x.time+y.time+1⟩

def cap (b : Bool) (v q : Nat) :=
  FromCircuit.cap v q+(if b then extendedCost (v+q) (3*q+1) else cost (v+q) (3*q+1))+1

variable (D : Circuit I q)
def issuedCircuit (b : Bool) := actual b (FromCircuit.encode D) (FromCircuit.valid D)

theorem assembled (b : Bool) :
    let z := issuedCircuit D b
    z.val=(if b then result (Extra.add D.triple) (known D.triple)
      else result D.triple (spare D.triple)) ∧
    z.time≤cap b D.inputs.seq.length q := by
  obtain ⟨a,c⟩ := FromCircuit.compile_ok D
  have e := congr_route b (FromCircuit.acceptable _ (FromCircuit.valid D))
      (Triple.valid D.triple) a
  dsimp only [issuedCircuit,actual,cap]
  rw [e]
  cases b
  · have t := bare_result D.triple
    dsimp only at t
    rw [D.sizes.1,D.sizes.2] at t
    exact ⟨t.1,Nat.succ_le_succ (Nat.add_le_add c t.2)⟩
  have t := known_result D.triple
  dsimp only at t
  rw [D.sizes.1,D.sizes.2] at t
  exact ⟨t.1,Nat.succ_le_succ (Nat.add_le_add c t.2)⟩

#print axioms assembled
end MDBudget.PriorityBoard
