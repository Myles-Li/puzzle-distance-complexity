/-
SPDX-License-Identifier: MIT
滑块最短解与次优解的步数至少相差二。
三循环的 A* 在严格低估且误差小于两步时，每次恰好展开 U−1 个不同盘。
精确值减一个刻度时，IDA* 首轮也恰展开这 U−1 个不同盘，次轮展开 4n−4 个盘。
-/
import NearTrials
import TinySolutions
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open OptimalSearch.AStar.Tie
variable {m L : Nat} {H : Normal n → Nat}

theorem path_color (p : Walk (RealEdge n) x k y) :
    (score n x+k)%2=score n y%2 := by
  induction p with
  | root => rfl
  | snoc _ e ih =>
    have := delta e
    omega

theorem two_gap (opt : Exact (RealEdge n) x y m) : Near.Gap (RealEdge n) x y m 2 := by
  intro k w
  have := opt.2 _ w
  have := path_color w
  have := path_color opt.1
  omega

theorem omit_goal (big : 3≤n) {xs : List (Normal n)}
    (clean : Distinct xs) (all : ∀ x, x∈xs ↔ Interval x ∧ x≠rowGoal n) :
    xs.length+1=boards n := by
  have c := Count.from_list clean all
  have full := c.union (Count.single (rowGoal n)) (fun _ a b => a.2 b)
  have same : Count (Interval (n:=n)) (xs.length+1) := by
    apply full.matching
    intro y
    constructor
    · intro i
      by_cases same : y=rowGoal n
      · exact .inr same
      exact .inl ⟨i,same⟩
    rintro (a|rfl)
    · exact a.1
    exact ⟨_,0,(exact_solution big).1,.root,rfl⟩
  exact same.unique (exact_interval big)

theorem precise_astar (big : 3≤n) (pos : 0<L)
    (low : Geo.Along (RealEdge n) (tiny n) (rowGoal n) H L (2*D n+4))
    (near : Near.Close (RealEdge n) (tiny n) (rowGoal n) H L 2)
    (adm : Admissible (RealEdge n) H L (rowGoal n))
    {st : AStar.State (Normal n)}
    (tr : AStar.PrefixRun (adjacent n) H L (tiny n) (rowGoal n) k st)
    (stop : AStar.Above H L (2*D n+4) st.queue) :
    k+1=boards n ∧ Distinct (st.history.map AStar.Node.x) ∧
    ∀ x, x∈st.history.map AStar.Node.x ↔ Interval x ∧ x≠rowGoal n := by
  have opt := exact_solution big
  have ret := returns_of_reverse (fun _ _ e => edge_rev e) opt.1
  obtain ⟨clean,cover⟩ := Near.all_once (standard_edges n) ret opt pos (two_gap opt) near adm low tr stop
  have size := omit_goal big clean cover
  have len : st.history.length=k := by
    clear size stop clean cover
    induction tr with
    | initRun => rfl
    | step _ _ _ ih => simp [AStar.expand,ih]
  rw [List.length_map,len] at size
  exact ⟨size,clean,cover⟩

noncomputable def discounted (n L : Nat) := tight (RealEdge n) (rowGoal n) L

theorem consistent_all (n L : Nat) :
    ∀ x y, RealEdge n x y → discounted n L x≤discounted n L y+L :=
  tight_consistent (fun _ _ e => edge_rev e) _ _

theorem precise_ida (big : 3≤n) (pos : 0<L) (prune : Bool) (fuel : Nat) :
    ∃ old w l,
    IDAStar.run (adjacent n) (discounted n L) L (tiny n) (rowGoal n) prune (fuel+2)=
      some ⟨w,L*(4*n-4),some ⟨L*(4*n-4)-1,old⟩,l⟩ ∧
    cardinal (old.map IDAStar.Frame.x)+1=boards n ∧
    (∀ x, x∈old.map IDAStar.Frame.x ↔ Interval x ∧ x≠rowGoal n) ∧
    IDAStar.Perfect.Route (RealEdge n) (IDAStar.root (tiny n)) l w ∧
    w.x=rowGoal n ∧ w.g=4*n-4 ∧ l.length=4*n-4 ∧ Distinct (l.map IDAStar.Frame.x) := by
  have opt := exact_solution big
  have ret := returns_of_reverse (fun _ _ e => edge_rev e) opt.1
  have cap := tight_below (RealEdge n) (rowGoal n) pos
  have near := Near.close_one (RealEdge n) (tiny n) (rowGoal n) (L:=L) (r:=2) (by omega)
  have initial := tight_error pos opt (by omega)
  obtain ⟨old,w,l,_,_,run,cover,path,goal,cost,size,clean⟩ :=
    Near.two_trials (standard_edges n) ret opt pos (two_gap opt) near cap.admissible
      (cap.route opt) initial prune fuel
  have a : 4*n-4=2*D n+4 := by unfold D;omega
  rw [a]
  refine ⟨old,w,l,?_,?_,cover,path,goal,cost,size,clean⟩
  · rw [show L*(2*D n+4)-1=discounted n L (tiny n) from by unfold discounted;omega]
    exact run
  apply omit_goal big (dedup_distinct _)
  intro x
  rw [mem_dedup]
  exact cover x

#print axioms precise_astar
#print axioms precise_ida
end Geo.Basin.Tiny

