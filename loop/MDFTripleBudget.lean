-- SPDX-License-Identifier: MIT
-- 三槽公式实表经二部图至已知最短解所用网络实表，费用为六次多项式。
import MDFTripleEdges
namespace MDBudget.FromTriple
open MDFlow MDFlow.Bip MDFlow.Bip.Source
variable {I J : Type} [DecidableEq I] [DecidableEq J]
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 800000

def build (f : Formula I J) := (graphB f).bind Bipartite.build

def vertices (d m : Nat) := 2*d+(2*d+1)*hubLen d m+1
def incidences (d m : Nat) := (2*d+1)*rayLen d m
def cap (d m : Nat) := graphCost d m+Bipartite.cap (vertices d m) (incidences d m)+1

theorem order (F : Triple I J) :
    Bipartite.v (graph F)=vertices (n F) (m F) ∧
    Bipartite.e (graph F)=incidences (n F) (m F) := by
  obtain ⟨a,b,c⟩ := sizes F
  rw [Bipartite.v,Bipartite.e,a,b,c]
  exact ⟨rfl,rfl⟩

theorem polynomial (F : Triple I J) :
    (build (encode F)).time≤cap (n F) (m F) := by
  obtain ⟨a,b⟩ := graph_ok F
  obtain ⟨u,w⟩ := order F
  have p := Bipartite.polynomial (graph F)
  rw [u,w] at p
  dsimp only [build,Bill.bind,cap]
  rw [a]
  exact Nat.succ_le_succ (Nat.add_le_add b p)

theorem correct (F : Triple I J) :
    Bipartite.Agrees (net (graph F)) (word (graph F) (modes empty))
      (build (encode F)).val := by
  dsimp only [build,Bill.bind]
  rw [(graph_ok F).1]
  exact Bipartite.correct (graph F)

#print axioms polynomial
#print axioms correct
end MDBudget.FromTriple
