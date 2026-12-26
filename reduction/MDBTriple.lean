-- SPDX-License-Identifier: MIT
import MDBGraph
import MDFTripleBudget
import MDFShortest
/-!
三槽公式实表直至单个标准滑块盘的显式计量。解数位段来自
MDFlow.Bip.Source.bit_slice，有一条已知的最短空格方向串。
-/
namespace MDBudget.Triple
open MDFlow MDFlow.Bip MDFlow.Bip.Source MDCalls MDJoin
set_option synthInstance.maxSize 4000
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
variable {I J : Type} [DecidableEq I] [DecidableEq J]

def Valid (a : FromTriple.Formula I J) :=
  ∃ F : MDFlow.Triple I J,a=FromTriple.encode F

theorem safe (a : FromTriple.Formula I J) (h : Valid a) :
    Source.Safe (Graph.lift (FromTriple.build a)).val := by
  obtain ⟨F,rfl⟩ := h
  exact (Graph.ready (b:=FromTriple.build (FromTriple.encode F))
    (FromTriple.correct F)).safe

def make (a : FromTriple.Formula I J) (h : Valid a) :=
  Graph.emit (FromTriple.build a) (safe a h)

def extent (d m : Nat) :=
  136*(FromTriple.vertices d m + FromTriple.incidences d m)+123

def cost (d m : Nat) :=
  FromTriple.cap d m+1+Output.overhead (extent d m)+1

variable (F : MDFlow.Triple I J)
theorem valid : Valid (FromTriple.encode F) := ⟨F,rfl⟩

theorem side : BIS.side (graph F)=extent (n F) (m F) := by
  have k := BIS.fit (graph F)
  change _=136*(Bipartite.v (graph F)+Bipartite.e (graph F))+123 at k
  rw [(FromTriple.order F).1,(FromTriple.order F).2] at k
  exact k

theorem issued :
    let b := make (FromTriple.encode F) (valid F)
    b.val=Graph.answer (graph F) ∧ b.time≤cost (n F) (m F) := by
  have r := Graph.emit_ok (graph F) (b:=FromTriple.build (FromTriple.encode F))
    (FromTriple.correct F)
  rw [side F] at r
  refine ⟨r.1,Nat.le_trans r.2 ?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right
    (FromTriple.polynomial F) 1) (Nat.le_refl _)) 1

theorem certified :
    let b := make (FromTriple.encode F) (valid F)
    let G := graph F
    let N := BIS.side G
    let X := BIS.start G
    let M := Geo.score N X
    b.val=Graph.answer G ∧ b.time≤cost (n F) (m F) ∧ N=extent (n F) (m F) ∧
    BIS.Shortest G b.val.steps ∧
    Card (BIS.Shortest G) (Arrow.Manhattan N X) ∧
    Card (fun v => (Test.guess N X M v).val=true) (Arrow.Manhattan N X) ∧
    satCount F=(Arrow.Manhattan N X / (2^((2*n F+1)*n F))) % (2^(2*n F+1)) := by
  have r := issued F
  refine ⟨r.1,r.2,side F,?_,exact_words F,?_,bit_slice F⟩
  · dsimp only; rw [r.1]; exact BIS.known _
  have a : Belt.Solid (BIS.side (graph F)) (BIS.start (graph F)) :=
    (printed (net (graph F))).solid
  exact Test.branches a _

#print axioms issued
#print axioms certified
end MDBudget.Triple
