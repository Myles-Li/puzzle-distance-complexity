-- SPDX-License-Identifier: MIT
-- 任意 n≥512，用同一个标准滑块起点同时比较严格低估、精确估价和平局一次切换。
import GeoTieRange
import TieProfile
import GeoDistant
import GeoFull
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo
open OptimalSearch.AStar.Tie
variable {n N q scale : Nat} {S u : Normal n}

def AllPolicies (n N : Nat) (S : Normal n) : Prop :=
  Hard n N S ∧ ManhattanGap n N S ∧ Stops n 1 S (score n) ∧
  ∀ L, 0<L → Spectrum n N L S ∧ Contrast n N L S ∧
    Stops n L S (exactScore n L) ∧ IDADirect n L S

theorem Cloud.policies (data : Cloud n N S) (many : 0<N) : AllPolicies n N S :=
  ⟨data.hard many,data.manhattan_gap,data.stop_manhattan many,
    fun _ pos => ⟨data.range pos,data.tie many pos,data.stop_exact many pos,data.ida_exact pos⟩⟩

theorem all_scales (big : 512≤n) :
    let q := n/256
    let N := Belt.fact q ^ q
    0<N ∧ 2^(inputBits n)≤N^6193152 ∧
      ∃ S : Normal n, DistantCloud n N (depth q) S ∧
        (depth q≤score n S ∧ score n S≤(n*n-1)*(2*(n-1))) ∧ AllPolicies n N S := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  obtain ⟨S,data⟩ := distant two fit (routes two fit)
  have high := depth_long two
  have many := positive (n/256)
  exact ⟨many,bit_growth big,S,data,data.range many,(data.cloud (by omega)).policies many⟩

theorem Cloud.curve (data : Cloud n N S) (pos : 0<scale) :
    ∃ xs, IntervalList (RealEdge n) S (rowGoal n) (score n S) xs ∧ N≤xs.length ∧
      let f := profile (adjacent n) (exactScore n scale) scale S (rowGoal n) (score n S)
      f 0=score n S ∧ f xs.length=xs.length ∧ UnitRises f xs.length := by
  obtain ⟨xs,h,curve⟩ := profile_curve (standard_edges n) data.returns data.2.1 pos
  refine ⟨xs,h,?_,curve⟩
  obtain ⟨_,opt,out,inj,paths⟩ := data
  have size := count_codes inj (Belt.index_fresh N) xs
    (fun i => (h.2 _).mpr ((paths i).2.mark opt))
  rwa [Belt.index_size,cardinal_distinct h.1] at size

end Geo
#print axioms Geo.Cloud.curve
#print axioms Geo.Cloud.policies
#print axioms Geo.all_scales
