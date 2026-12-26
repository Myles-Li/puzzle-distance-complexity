-- SPDX-License-Identifier: MIT
-- 未打折曼哈顿和也允许相反的平局表现。短运行给定一条路径作同分同深的选择序列。
import GeoTieIDA
import TieGuidedRun
import TieExtrema
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo
open OptimalSearch.AStar.Tie
variable {n N q scale : Nat} {S u : Normal n}

theorem score_admissible (n : Nat) :
    Admissible (RealEdge n) (score n) 1 (rowGoal n) := by
  intro x k path; rw [Nat.one_mul]; exact score_le path

theorem score_monotone (n : Nat) : Monotone (RealEdge n) (score n) 1 :=
  fun {_ _} e => score_step e

theorem Cloud.replay_manhattan (data : Cloud n N S)
    {past : List (AStar.Node (Normal n))}
    (path : Chain (RealEdge n) S past ⟨rowGoal n,score n S⟩) :
    ∃ st, guided (adjacent n) (score n) 1 (rowGoal n) true (score n S+1)
      (past.reverse++[⟨rowGoal n,score n S⟩]) (AStar.init S)=
        some (st,⟨rowGoal n,score n S⟩) ∧
      Done (adjacent n) (score n) 1 S (rowGoal n) true (score n S) st
        ⟨rowGoal n,score n S⟩ ∧ st.history=past ∧
      cardinal (st.history.map AStar.Node.x)=score n S := by
  obtain ⟨st,result,done,same⟩ := replay_shortest (standard_edges n) (score_admissible n)
    (score_monotone n) (Nat.one_mul _).symm data.2.1 path
  refine ⟨st,result,done,same,?_⟩
  rw [same,cardinal_distinct (path.unique data.2.1.2),List.length_map,path.length]

def ManhattanGap (n N : Nat) (S : Normal n) : Prop :=
  let D := score n S
  ∃ a u b advice,
    trial (adjacent n) (score n) 1 D S (rowGoal n) false=some (a,u) ∧
    guided (adjacent n) (score n) 1 (rowGoal n) true (D+1) advice
      (AStar.init S)=some (b,⟨rowGoal n,D⟩) ∧
    advice.length=D+1 ∧
    u.x=rowGoal n ∧ u.g=D ∧
    Chain (RealEdge n) S b.history ⟨rowGoal n,D⟩ ∧
    cardinal (b.history.map AStar.Node.x)=D ∧
    N≤cardinal (a.history.map AStar.Node.x)

theorem Cloud.manhattan_gap (data : Cloud n N S) : ManhattanGap n N S := by
  obtain ⟨a,u,result,goal,depth,size⟩ := data.manhattan_shallow
  obtain ⟨past,path⟩ := chain_of_walk data.2.1.1
  obtain ⟨b,short,_,same,len⟩ := data.replay_manhattan path
  refine ⟨a,u,b,_,result,short,?_,goal,depth,by rw [same]; exact path,len,size⟩
  rw [List.length_append,List.length_reverse,path.length]; rfl

theorem all_ties (two : 2≤q) (fit : 256*q≤n) (net : Network n q) :
    ∃ S, Cloud n (multiplicity q) S ∧
      ManhattanGap n (multiplicity q) S ∧ Stops n 1 S (score n) ∧
      ∀ L, 0<L → Contrast n (multiplicity q) L S ∧ Stops n L S (exactScore n L) ∧
        IDADirect n L S := by
  obtain ⟨S,data,exactH⟩ := cloud_exact two fit net
  exact ⟨S,data,data.manhattan_gap,data.stop_manhattan (positive q),exactH⟩

end Geo
#print axioms Geo.Cloud.replay_manhattan
#print axioms Geo.Cloud.manhattan_gap
#print axioms Geo.all_ties
