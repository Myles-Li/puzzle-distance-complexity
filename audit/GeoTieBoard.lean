-- SPDX-License-Identifier: MIT
-- 将成本、可逆性和共同最短路标记接到标准行序盘。
import TieResults
import GeoMiddle
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo
open OptimalSearch.AStar.Tie
variable {n N q scale : Nat} {S u : Normal n}

theorem tile_diameter {x y : XY} (hx : InBoard n x) (hy : InBoard n y) :
    md x y ≤ 2*(n-1) := by
  unfold InBoard at *
  unfold md
  omega

theorem sum_ceiling {T : Type} (f : T → Nat) (m : Nat) (h : ∀ i, f i≤m) (l : List T) :
    total (l.map f)≤l.length*m := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    rw [List.map_cons,total,List.length_cons,Nat.succ_mul]
    have := h i
    omega

theorem score_ceiling (full : Filled n S) :
    score n S ≤ (n*n-1)*(2*(n-1)) := by
  have pos : 0<n := by
    have h := full.1.blank
    unfold InBoard at h
    omega
  have goal := goal_full pos
  have bound : ∀ i, weight (rowGoal n) S i≤2*(n-1) :=
    fun i => tile_diameter (goal.1.labeled i) (full.1.labeled i)
  have := sum_ceiling _ _ bound (labels n)
  rw [labels,Belt.index_size] at this
  exact this

theorem Geodesic.mark (geo : Geodesic n S u) (opt : Exact (RealEdge n) S (rowGoal n) (score n S)) :
    Between (RealEdge n) S (rowGoal n) (score n S) u ∧ u≠rowGoal n := by
  obtain ⟨g,h,a,b,e,p⟩ := geo
  refine ⟨⟨g,h,a,b,e⟩,?_⟩
  intro solved
  rw [solved] at a
  have := opt.2 _ a
  omega

theorem Cloud.positive (many : 0<N) (data : Cloud n N S) : 0<score n S := by
  obtain ⟨_,_,out,_,paths⟩ := data
  obtain ⟨_,_,_,_,e,p⟩ := (paths ⟨0,many⟩).2
  omega

theorem Cloud.returns (data : Cloud n N S) : Returns (RealEdge n) S (rowGoal n) := by
  intro x k path
  exact ⟨_,(reverse_path path).join data.2.1.1⟩

theorem Cloud.shallow {h : Normal n → Nat} (data : Cloud n N S)
    (adm : Admissible (RealEdge n) h scale (rowGoal n)) {st goal k}
    (done : Done (adjacent n) h scale S (rowGoal n) false k st goal) :
    N≤cardinal (st.history.map AStar.Node.x) := by
  obtain ⟨_,opt,out,inj,paths⟩ := data
  have := shallow_many (standard_edges n) adm opt.2 done out inj
    (fun i => (paths i).2.mark opt) (Belt.indices N) (Belt.index_fresh _)
  rwa [Belt.index_size] at this

end Geo
#print axioms Geo.score_ceiling
#print axioms Geo.Cloud.shallow
