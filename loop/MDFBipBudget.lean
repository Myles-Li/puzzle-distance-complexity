-- SPDX-License-Identifier: MIT
-- 二部图实表到含见证的网络实表。二次记录费用足够。
import MDFBipTrace
namespace MDBudget.Bipartite
open MDFlow MDScene MDFlow.Bip DirectedTRVB
open MDBudget.Input (mapB map_ok flat_edge)
variable {L R E : Type} [DecidableEq L] [DecidableEq R] [DecidableEq E]

structure Bundle (L R E : Type) where
  taps : List (Tap L R)
  clocks : List E
  guard : Tap L R
  wire : Edges L R E
  trace : List (Event L R E)

def build (a : GraphData L R E) : Bill (Bundle L R E) :=
  let t := tapB a
  let c := mapB Prod.fst a.edges
  let w := wireB a t.val
  let z := traceB w.val
  ⟨⟨t.val,c.val,none,w.val,z.val⟩,t.time+c.time+w.time+z.time+1⟩

def cap (u m : Nat) := 5*u+2*m+5+wireCost u m+traceCost u m

theorem edge_count (G : Graph L R E) : (encode G).edges.length=e G :=
  List.length_map _ _

theorem indices (G : Graph L R E) : (encode G).edges.map Prod.fst=G.edges.seq := by
  simp [encode,List.map_map,Function.comp_def,line]

theorem polynomial (G : Graph L R E) :
    (build (encode G)).time≤cap (v G) (e G) := by
  obtain ⟨a,b⟩ := taps_ok G
  obtain ⟨u,y⟩ := wire_ok G
  have z := (trace_ok G).2
  dsimp only [build,cap]
  rw [a,u,(map_ok _ _).2,edge_count]
  omega

def Agrees (N : Net (Tap L R) E) (xs : List (Event L R E)) (a : Bundle L R E) : Prop :=
  a.taps=N.taps.seq ∧ a.clocks=N.clocks.seq ∧ a.guard=N.guard ∧
  (∀ p q,(p,q)∈a.wire ↔ N.wire p=q) ∧
  a.wire.length=3*N.taps.seq.length+2*N.clocks.seq.length+1 ∧
  a.trace=xs

theorem correct (G : Graph L R E) :
    Agrees (net G) (word G (modes empty)) (build (encode G)).val := by
  dsimp only [Agrees,build]
  rw [(taps_ok G).1,(wire_ok G).1,(map_ok _ _).1,indices,(trace_ok G).1]
  refine ⟨rfl,rfl,rfl,flat_edge (partition G) _,?_,rfl⟩
  rw [wiresLen,width]
  change _=3*(taps G).seq.length+2*e G+1
  rw [tap_len]

theorem expanded (u m : Nat) :
    cap u m=22*(u*u)+25*(u*m)+4*(m*m)+42*u+23*m+24 := by
  simp only [cap,wireCost,traceCost,Nat.mul_add,Nat.add_mul,Nat.mul_assoc]
  have a (i j : Nat) : u*(i*j)=i*(u*j) := Nat.mul_left_comm _ _ _
  have b (i j : Nat) : m*(i*j)=i*(m*j) := Nat.mul_left_comm _ _ _
  simp only [a,b,Nat.mul_comm m u]
  omega

#print axioms correct
#print axioms polynomial
#print axioms expanded
end MDBudget.Bipartite
