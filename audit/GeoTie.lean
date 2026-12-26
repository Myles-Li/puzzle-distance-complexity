-- SPDX-License-Identifier: MIT
-- 精确估价、同一初盘和固定后继表。小 g 平局穷尽最短路区间，大 g 平局只沿一条最短路。
import GeoTieBoard
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo
open OptimalSearch.AStar.Tie
variable {n N q scale : Nat} {S u : Normal n}

noncomputable def exactScore (n scale : Nat) : Normal n → Nat :=
  exactH (RealEdge n) (rowGoal n) scale

def Contrast (n N scale : Nat) (S : Normal n) : Prop :=
  let D := score n S
  let H := exactScore n scale
  0<D ∧ D≤(n*n-1)*(2*(n-1)) ∧
  ∃ a u b v,
    trial (adjacent n) H scale D S (rowGoal n) false=some (a,u) ∧
    trial (adjacent n) H scale D S (rowGoal n) true=some (b,v) ∧
    u.x=rowGoal n ∧ v.x=rowGoal n ∧ u.g=D ∧ v.g=D ∧
    Chain (RealEdge n) S b.history v ∧
    cardinal (b.history.map AStar.Node.x)=D ∧
    N≤cardinal (a.history.map AStar.Node.x) ∧
    ∀ x, x∈a.history.map AStar.Node.x ↔
      Between (RealEdge n) S (rowGoal n) D x ∧ x≠rowGoal n

theorem Cloud.tie (many : 0<N) (data : Cloud n N S) (pos : 0<scale) :
    Contrast n N scale S := by
  obtain ⟨a,u,k,b,v,p,q,shallow,deep,d,e,path,_,cnt,cover⟩ :=
    both_exact (standard_edges n) data.returns data.2.1 pos
  exact ⟨data.positive many,score_ceiling data.1,a,u,b,v,p,q,shallow.goal,deep.goal,d,e,path,
    cnt,data.shallow (admissible_exact _ _ _) shallow,cover⟩

theorem tie_cloud (two : 2≤q) (fit : 256*q≤n) (net : Network n q) :
    ∃ S, Cloud n (multiplicity q) S ∧ ∀ L, 0<L → Contrast n (multiplicity q) L S := by
  obtain ⟨S,data⟩ := cloud two fit net
  exact ⟨S,data,fun _ pos => data.tie (positive q) pos⟩

theorem Cloud.manhattan_shallow (data : Cloud n N S) :
    ∃ a u, trial (adjacent n) (score n) 1 (score n S) S (rowGoal n) false=some (a,u) ∧
      u.x=rowGoal n ∧ u.g=score n S ∧ N≤cardinal (a.history.map AStar.Node.x) := by
  have adm : Admissible (RealEdge n) (score n) 1 (rowGoal n) := by
    intro x d p
    rw [Nat.one_mul]
    exact score_le p
  obtain ⟨a,u,k,out,done,opt⟩ :=
    solves (standard_edges n) adm (by decide) data.2.1.1 false
  exact ⟨a,u,out,done.goal,
    Nat.le_antisymm (opt.2 _ data.2.1.1) (data.2.1.2 _ opt.1),data.shallow adm done⟩

end Geo
#print axioms Geo.Cloud.tie
#print axioms Geo.tie_cloud
#print axioms Geo.Cloud.manhattan_shallow
