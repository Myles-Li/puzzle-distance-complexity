/-
SPDX-License-Identifier: MIT
实际执行 IDA*，逐轮给出展开总次数及不同盘面数。任意不重复且完整的后继表均可。
同时给出同一估价下所有普通 A* 平局在三循环盘上的精确展开数。
-/
import TinyHistory
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Near OptimalSearch.IDAStar OptimalSearch.AStar.Tie
variable {scale : Nat} {next : Normal n → List (Normal n)}

theorem run_tree (big : 3≤n) (pos : 0<scale)
    (enum : Enumerates (RealEdge n) next) (fresh : ∀ x, Distinct (next x))
    (prune : Bool) (fuel : Nat) :
    ∃ old w l,
    IDAStar.run next (discounted n scale) scale (tiny n) (rowGoal n) prune (fuel+2)=
      some ⟨w,scale*(4*n-4),some ⟨scale*(4*n-4)-1,old⟩,l⟩ ∧
    old.length=prefixes n ∧ cardinal (old.map Frame.x)+1=boards n ∧
    (∀ x, x∈old.map Frame.x ↔ Interval x ∧ x≠rowGoal n) ∧
    Perfect.Route (RealEdge n) (root (tiny n)) l w ∧
    w.x=rowGoal n ∧ w.g=4*n-4 ∧ l.length=4*n-4 ∧ Distinct (l.map Frame.x) := by
  have opt := exact_solution big
  have ret := returns_of_reverse (fun _ _ e => edge_rev e) opt.1
  have cap := tight_below (RealEdge n) (rowGoal n) pos
  have near := Near.close_one (RealEdge n) (tiny n) (rowGoal n) (L:=scale) (r:=2) (by omega)
  have initial := tight_error pos opt (by omega)
  obtain ⟨old,w,l,bad,_,go,cover,path,goal,cost,size,clean⟩ :=
    Near.two_trials enum ret opt pos (two_gap opt) near cap.admissible
      (cap.route opt) initial prune fuel
  have a : 4*n-4=2*D n+4 := by unfold D;omega
  rw [a]
  refine ⟨old,w,l,?_,raw_count big pos enum fresh (cap.route opt) near bad,?_,
    cover,path,goal,cost,size,clean⟩
  · rw [show scale*(2*D n+4)-1=discounted n scale (tiny n) from by unfold discounted;omega]
    exact go
  apply omit_goal big (dedup_distinct _)
  intro x
  rw [mem_dedup]
  exact cover x

theorem run_graph (big : 3≤n) (pos : 0<scale)
    {st : AStar.State (Normal n)} {v : AStar.Node (Normal n)}
    (tr : AStar.PrefixRun (adjacent n) (discounted n scale) scale (tiny n) (rowGoal n) k st)
    (least : AStar.Minimum (discounted n scale) scale st.queue v)
    (goal : v.x=rowGoal n) :
    k+1=boards n ∧ Distinct (st.history.map AStar.Node.x) ∧
    ∀ x, x∈st.history.map AStar.Node.x ↔ Interval x ∧ x≠rowGoal n := by
  have opt := exact_solution big
  have cap := tight_below (RealEdge n) (rowGoal n) pos
  have near := Near.close_one (RealEdge n) (tiny n) (rowGoal n) (L:=scale) (r:=2) (by omega)
  have stop := AStar.popped_above (AStar.run_inv (standard_edges n) tr) opt.2 least goal
  exact precise_astar big pos (cap.route opt) near cap.admissible tr stop

theorem five_tree (pos : 0<scale) (prune : Bool) (fuel : Nat) :
    ∃ old w l,
    IDAStar.run (adjacent 5) (discounted 5 scale) scale (tiny 5) (rowGoal 5) prune (fuel+2)=
      some ⟨w,scale*16,some ⟨scale*16-1,old⟩,l⟩ ∧
    old.length=249 ∧ cardinal (old.map Frame.x)=197 ∧ w.x=rowGoal 5 ∧ w.g=16 ∧
    l.length=16 ∧ old.length+l.length=265 ∧ Distinct (l.map Frame.x) := by
  obtain ⟨old,w,l,go,k,c,_,_,goal,cost,size,clean⟩ :=
    run_tree (n:=5) (by decide) pos (standard_edges 5) adjacent_clean prune fuel
  have a : prefixes 5=249 := by simp [prefixes,D,peaks,arms,lane]
  have b : boards 5=198 := by simp [boards,peaks,arms,lane]
  exact ⟨old,w,l,go,k.trans a,by omega,goal,cost,size,by omega,clean⟩

theorem five_graph (pos : 0<scale)
    {st : AStar.State (Normal 5)} {v : AStar.Node (Normal 5)}
    (tr : AStar.PrefixRun (adjacent 5) (discounted 5 scale) scale (tiny 5) (rowGoal 5) k st)
    (least : AStar.Minimum (discounted 5 scale) scale st.queue v)
    (goal : v.x=rowGoal 5) : k=197 ∧ Distinct (st.history.map AStar.Node.x) := by
  have b : boards 5=198 := by simp [boards,peaks,arms,lane]
  obtain ⟨size,d,_⟩ := run_graph (by decide) pos tr least goal
  exact ⟨by omega,d⟩

#print axioms run_tree
#print axioms run_graph
#print axioms five_tree
#print axioms five_graph
end Geo.Basin.Tiny

