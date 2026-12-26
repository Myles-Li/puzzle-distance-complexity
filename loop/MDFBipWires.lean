-- SPDX-License-Identifier: MIT
-- 各边按输入顺序进入对应的两个子程序，再由原有的首尾闭合算法布线。
import MDFBipRows
namespace MDBudget.Bipartite
open MDFlow MDScene MDFlow.Bip DirectedTRVB Port
open MDBudget.Input (mapB map_ok optionalB optional_ok collect collect_val collect_time
  linksB links_ok flatten flat_size flat_edge flat_lookup)
variable {L R E : Type} [DecidableEq L] [DecidableEq R]

abbrev Edges (L R E : Type) := List (Base (Tap L R) E × Base (Tap L R) E)
def len (u m : Nat) := 2*(u+m)

def codeB (a : GraphData L R E) (p : List (Tap L R)) :
    Option (Tap L R) → Bill (List (Event L R E))
  | none => mainB p
  | some t => bodyB a t

theorem code_ok (G : Graph L R E) (k : Option (Tap L R)) :
    (codeB (encode G) (taps G).seq k).val=(program G).code k ∧
    (codeB (encode G) (taps G).seq k).time≤5*(v G+e G)+4 ∧
    (codeB (encode G) (taps G).seq k).val.length≤len (v G) (e G) := by
  cases k with
  | none =>
    obtain ⟨a,b,c⟩ := main_ok G
    dsimp only [codeB,len]
    exact ⟨a,by omega,by omega⟩
  | some t =>
    obtain ⟨a,b,c⟩ := body_ok G t
    dsimp only [codeB,len]
    exact ⟨a,by omega,by omega⟩

def tableB (a : GraphData L R E) (p : List (Tap L R)) (k : Option (Tap L R)) :
    Bill (Edges L R E) :=
  let c := codeB a p k
  let l := mapB some c.val
  let w := linksB (marker k) l.val (marker k)
  ⟨w.val,c.time+l.time+w.time+1⟩

theorem table_ok (G : Graph L R E) (k : Option (Tap L R)) :
    (tableB (encode G) (taps G).seq k).val=(program G).table k ∧
    (tableB (encode G) (taps G).seq k).time+
      (tableB (encode G) (taps G).seq k).val.length≤13*(v G+e G)+8 := by
  obtain ⟨a,b,c⟩ := code_ok G k
  rw [len] at c
  dsimp only [tableB]
  rw [(links_ok _ _ _).2.2,(links_ok _ _ _).1,(links_ok _ _ _).2.1,
      (map_ok _ _).1,(map_ok _ _).2,List.length_map]
  exact ⟨by rw [a];rfl,by omega⟩

def wireCost (u m : Nat) := 2*u+5+(13*(u+m)+10)*(u+1)

def wireB (a : GraphData L R E) (p : List (Tap L R)) : Bill (Edges L R E) :=
  (optionalB (.one p)).bind (collect (tableB a p))

def wires (G : Graph L R E) := flatten (program G) (taps G)

theorem wire_ok (G : Graph L R E) :
    (wireB (encode G) (taps G).seq).val=wires G ∧
    (wireB (encode G) (taps G).seq).time≤wireCost (v G) (e G) := by
  obtain ⟨u,w⟩ := optional_ok (.one (taps G).seq) (taps G) rfl
  have f : (fun k => (tableB (encode G) (taps G).seq k).val)=(program G).table :=
    funext (fun k => (table_ok G k).1)
  have z := collect_time (tableB (encode G) (taps G).seq) (optional (taps G)).seq
      (13*(v G+e G)+8) (fun k _ => (table_ok G k).2)
  rw [optional_size,tap_len,Nat.add_assoc _ 8 2,show (8:Nat)+2=10 from rfl] at z
  dsimp only [wireB,Bill.bind,wireCost]
  rw [u,w,collect_val,f,tap_len]
  exact ⟨rfl,by change 1+2*v G+2+_+1≤_;omega⟩

def width (G : Graph L R E) := 3*v G+2*e G+1
theorem wiresLen (G : Graph L R E) : (wires G).length=width G := by
  rw [wires,flat_size (partition G) _ G.edges,tap_len,width,e]

#print axioms wire_ok
#print axioms wiresLen
end MDBudget.Bipartite
