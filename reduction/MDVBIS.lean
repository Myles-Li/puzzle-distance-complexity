-- SPDX-License-Identifier: MIT
import MDVArrows
import MDFBipartite

/-!
无额外承诺的有限二部图。每个独立集给唯一最短空格方向串，反之亦然。
用空集给出一条明文最短解，最短长度恰等于真实逐牌曼哈顿和。
-/
namespace MDCalls.BIS
open MDVisit MDJoin MDGrid Parking Belt.Reversed OptimalSearch MDFlow.Bip
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2000
variable {L R E : Type} [DecidableEq L] [DecidableEq R] [DecidableEq E]
    (G : Graph L R E) {s t : Set L R} {ws : Word} {ds : List Arrow.Dir}

def side := (layout (net G)).n
def start := board (side G) (printing (net G))
def length := amount (printing (net G))

def steps (s : Set L R) := Script.send (net G) (modes s) (word G (modes s))
def pick (ws : Word) := MDFlow.Bip.read (Script.parse (net G) ws)
def directions (s : Set L R) := Arrow.toList (side G) (steps G s)
def chosen (ds : List Arrow.Dir) := pick G (Arrow.ofList (side G) (start G).2 ds)

def Shortest (ds : List Arrow.Dir) :=
  Arrow.Moves (side G) (start G) ds (rowGoal (side G)) ∧
  Exact (RealEdge (side G)) (start G) (rowGoal (side G)) ds.length

theorem fit : side G=136*(G.left.seq.length+G.right.seq.length+1+G.edges.seq.length)+123 := by
  rw [side,MDGrid.size,(MDFlow.Bip.size G).1,(MDFlow.Bip.size G).2]

theorem score : Geo.score (side G) (start G)=length G := (printed (net G)).score

theorem small : ∀ i, Geo.weight (rowGoal (side G)) (start G) i≤2 :=
  (printed (net G)).short (printed_short (net G))

theorem print_steps (good : IsSet G s) : Script.ExactWord (net G) (steps G s) :=
  Script.send_exact (net G) (MDFlow.Bip.forward G good).1 (MDFlow.Bip.forward G good).2

theorem pick_steps (good : IsSet G s) : pick G (steps G s)=s := by
  rw [pick,steps,Script.parse_send _ (MDFlow.Bip.forward G good).1,read_modes]

theorem steps_pick (exactW : Script.ExactWord (net G) ws) :
    IsSet G (pick G ws) ∧ steps G (pick G ws)=ws := by
  obtain ⟨xs,valid,off,again⟩ := Script.send_parse (net G) exactW
  obtain ⟨good,e₁,e₂⟩ := MDFlow.Bip.recover G _ valid off
  refine ⟨good,?_⟩
  rw [steps,pick,e₂,e₁,again]

theorem optimum : Exact (RealEdge (side G)) (start G) (rowGoal (side G)) (length G) := by
  obtain ⟨path,len⟩ := print_steps G (empty_set G)
  refine ⟨?_,fun k alt => (score G) ▸ Geo.score_le alt⟩
  rw [length,←len]
  exact MDJoin.Follows.walk path

theorem emit (good : IsSet G s) :
    Shortest G (directions G s) ∧ chosen G (directions G s)=s := by
  obtain ⟨path,len⟩ := print_steps G good
  have h : MDJoin.Follows (side G) (start G) (steps G s) (rowGoal (side G)) := path
  obtain ⟨run,back⟩ := Arrow.encode h
  refine ⟨⟨run,?_⟩,?_⟩
  · rw [directions,Arrow.to_length,len]
    exact optimum G
  rw [chosen,directions,back,pick_steps G good]

theorem recover (good : Shortest G ds) :
    IsSet G (chosen G ds) ∧ directions G (chosen G ds)=ds := by
  obtain ⟨run,price⟩ := good
  have eq := Nat.le_antisymm (price.2 _ (optimum G).1) ((optimum G).2 _ price.1)
  have ok : Script.ExactWord (net G) (Arrow.ofList (side G) (start G).2 ds) :=
    ⟨Arrow.decode run,(Arrow.of_length _ _ _).trans eq⟩
  obtain ⟨g,back⟩ := steps_pick G ok
  refine ⟨g,?_⟩
  rw [directions,chosen,back,Arrow.to_of]

theorem known : Shortest G (directions G empty) := (emit G (empty_set G)).1

theorem inj (a : IsSet G s) (b : IsSet G t) (e : directions G s=directions G t) : s=t :=
  (emit G a).2.symm.trans ((congrArg (chosen G) e).trans (emit G b).2)

theorem bijection :
    (∀ s, IsSet G s → Shortest G (directions G s) ∧ chosen G (directions G s)=s) ∧
    (∀ ds, Shortest G ds → IsSet G (chosen G ds) ∧ directions G (chosen G ds)=ds) :=
  ⟨fun _ => emit G,fun _ => recover G⟩

#print axioms directions
#print axioms chosen
#print axioms fit
#print axioms score
#print axioms small
#print axioms optimum
#print axioms known
#print axioms bijection

end MDCalls.BIS
