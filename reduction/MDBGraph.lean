-- SPDX-License-Identifier: MIT
import MDBSystem
import MDBCount
import MDFBipBudget
/-!
以二部图的三个显式表为输入，得到带一条已知最短解的真盘。
计量包含代表空独立集的已知解。计数函数按全部合法方向串定义，
接受分支数和最短解数都恰好是独立集数。
-/
namespace MDBudget.Graph
open MDFlow.Bip MDCalls MDJoin
set_option synthInstance.maxSize 2000
set_option maxRecDepth 5500
set_option maxHeartbeats 2000000
variable {L R E : Type} [DecidableEq L] [DecidableEq R] [DecidableEq E]

def lift (b : Bill (Bipartite.Bundle L R E)) : Bill (Source.Data (Tap L R) E) :=
  ⟨⟨b.val.taps,b.val.clocks,b.val.guard,b.val.wire,b.val.trace⟩,b.time+1⟩

theorem ready {b : Bill (Bipartite.Bundle L R E)} {N : MDFlow.Net (Tap L R) E}
    {xs : List (Event L R E)} (h : Bipartite.Agrees N xs b.val) :
    Source.Ready N xs (lift b).val :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

def emit (b : Bill (Bipartite.Bundle L R E)) (h : Source.Safe (lift b).val) :=
  Output.fromData (lift b) h (modes empty)

def answer (G : MDFlow.Bip.Graph L R E) : Output.Result :=
  ⟨BIS.side G,Output.entries (BIS.side G) (BIS.start G),BIS.directions G empty⟩

theorem emit_ok (G : MDFlow.Bip.Graph L R E) {b : Bill (Bipartite.Bundle L R E)}
    (h : Bipartite.Agrees (net G) (word G (modes empty)) b.val) :
    (emit b (ready (b:=b) h).safe).val=answer G ∧
    (emit b (ready (b:=b) h).safe).time≤b.time+1+Output.overhead (BIS.side G)+1 :=
  Output.fromData_ok (net G) (b:=lift b) (ready (b:=b) h) (known G).1

def Valid (a : Bipartite.GraphData L R E) :=
  ∃ G : MDFlow.Bip.Graph L R E,a=Bipartite.encode G

theorem safe (a : Bipartite.GraphData L R E) (h : Valid a) :
    Source.Safe (lift (Bipartite.build a)).val := by
  obtain ⟨G,rfl⟩ := h
  exact (ready (b:=Bipartite.build (Bipartite.encode G)) (Bipartite.correct G)).safe

def make (a : Bipartite.GraphData L R E) (h : Valid a) :=
  emit (Bipartite.build a) (safe a h)

def cost (u m : Nat) :=
  22*(u*u)+25*(u*m)+4*(m*m)+42*u+23*m+24+1+
    Output.overhead (136*(u+m)+123)+1

variable (G : MDFlow.Bip.Graph L R E)

theorem valid : Valid (Bipartite.encode G) := ⟨G,rfl⟩

theorem issued :
    let b := make (Bipartite.encode G) (valid G)
    b.val=answer G ∧ b.time≤cost (Bipartite.v G) (Bipartite.e G) := by
  have r := emit_ok G (b:=Bipartite.build (Bipartite.encode G)) (Bipartite.correct G)
  have m := Bipartite.polynomial G
  rw [Bipartite.expanded] at m
  rw [BIS.fit] at r
  refine ⟨r.1,Nat.le_trans r.2 ?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right m 1)
    (Nat.le_refl _)) 1

theorem certified :
    let b := make (Bipartite.encode G) (valid G)
    let n := BIS.side G
    let X := BIS.start G
    let M := Geo.score n X
    b.val=answer G ∧ b.time≤cost (Bipartite.v G) (Bipartite.e G) ∧
    BIS.Shortest G b.val.steps ∧
    Card (BIS.Shortest G) (number G) ∧
    Arrow.census n X M=number G ∧
    Card (fun v => (Test.guess n X M v).val=true) (number G) := by
  have r := issued G
  refine ⟨r.1,r.2,?_,BIS.card G,BIS.counted G,?_⟩
  · dsimp only; rw [r.1]; exact BIS.known G
  have dense : Belt.Solid (BIS.side G) (BIS.start G) := (printed (net G)).solid
  have h := Test.branches dense (Geo.score (BIS.side G) (BIS.start G))
  have c := BIS.counted G
  unfold Arrow.Manhattan at c
  rw [c] at h
  exact h

#print axioms issued
#print axioms certified
end MDBudget.Graph
