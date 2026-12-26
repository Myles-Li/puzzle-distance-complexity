-- SPDX-License-Identifier: MIT
import MDBTriple
import MDBCheck
import MDFOracleTape
/-!
仅把边长和逐牌位置表交给一次计数查询。即使查询只保证在 D=M 的真盘上
返回最短方向串数，下述费用和解数结论仍成立。查询内部的求值费用不计入。
-/
namespace MDBudget.Oracle
open Parking MDFlow MDFlow.Bip MDFlow.Bip.Source MDCalls MDJoin Belt.Reversed OptimalSearch
set_option synthInstance.maxSize 4000
set_option maxRecDepth 8000
set_option maxHeartbeats 450000

abbrev Ask := (n : Nat) → Output.Sheet n → List Bool

def Answers (q : Ask) :=
  ∀ (n : Nat) (X : Normal n),Belt.Solid n X →
    X.2=(↑n,↑n) → (∀ i, Geo.weight (rowGoal n) X i≤2) →
    25*Geo.score n X≤n*n → n*n≤68*Geo.score n X →
    Exact (RealEdge n) X (rowGoal n) (Geo.score n X) →
    Card (fun ds => Arrow.Moves n X ds (rowGoal n) ∧
      Exact (RealEdge n) X (rowGoal n) ds.length)
      (Binary.value (q n (Output.entries n X)))

theorem on_graph (q : Ask) (ok : Answers q)
    {L R E : Type} [DecidableEq L] [DecidableEq R] [DecidableEq E]
    (G : MDFlow.Bip.Graph L R E) :
    Binary.value (q (Graph.answer G).n (Graph.answer G).sheet)=number G := by
  have full : Belt.Solid (BIS.side G) (BIS.start G) := (printed (net G)).solid
  have low : Exact (RealEdge (BIS.side G)) (BIS.start G)
      (rowGoal (BIS.side G)) (Geo.score (BIS.side G) (BIS.start G)) := by
    rw [BIS.score]; exact BIS.optimum G
  have area := BIS.area G
  rw [←BIS.score] at area
  have w := ok _ _ full rfl (BIS.small G) area.1 area.2 low
  exact Card.unique w (BIS.card G)

variable {I J : Type} [DecidableEq I] [DecidableEq J]

def use (q : Ask) (a : FromTriple.Formula I J) (x : Bill Output.Result) :
    Bill (List Bool) :=
  let y := Answer.decode a (q x.val.n x.val.sheet)
  ⟨y.val,x.time+y.time+1⟩

def one (q : Ask) (a : FromTriple.Formula I J) (h : MDBudget.Triple.Valid a) :=
  use q a (MDBudget.Triple.make a h)

def cost (d m : Nat) := MDBudget.Triple.cost d m+Answer.cap d+1

theorem per (q : Ask) (ok : Answers q) (F : MDFlow.Triple I J)
    (x : Bill Output.Result) (eq : x.val=Graph.answer (graph F))
    (time : x.time≤MDBudget.Triple.cost (n F) (m F)) :
    let r := use q (FromTriple.encode F) x
    Binary.value r.val=satCount F ∧
    r.time≤cost (n F) (m F) ∧ r.val.length≤2*n F+1 := by
  have a : Binary.value (q x.val.n x.val.sheet)=oracle F := by
    rw [eq,oracle,BIS.counted]
    exact on_graph q ok (graph F)
  have z := Answer.decode_ok F _ a
  exact ⟨z.1,Nat.add_le_add_right (Nat.add_le_add time z.2.1) 1,z.2.2⟩

theorem counted (q : Ask) (ok : Answers q) (F : MDFlow.Triple I J) :
    let r := one q (FromTriple.encode F) (MDBudget.Triple.valid F)
    Binary.value r.val=satCount F ∧
    r.time≤cost (n F) (m F) ∧ r.val.length≤2*n F+1 := by
  have r := MDBudget.Triple.issued F
  exact per q ok F (MDBudget.Triple.make (FromTriple.encode F) (MDBudget.Triple.valid F)) r.1 r.2

#print axioms on_graph
#print axioms counted
end MDBudget.Oracle
