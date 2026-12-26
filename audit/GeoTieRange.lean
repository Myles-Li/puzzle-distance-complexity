-- SPDX-License-Identifier: MIT
-- 在同一行序目标盘上，对每个整数预算都可只切换一次平局规则，恰好展开指定数量的不同状态。
import GeoTieGuide
import TieRange
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo
open OptimalSearch.AStar.Tie
variable {n N q scale : Nat} {S u : Normal n}

def Spectrum (n N scale : Nat) (S : Normal n) :=
  let D := score n S
  ∃ xs, IntervalList (RealEdge n) S (rowGoal n) D xs ∧ N≤xs.length ∧
    ∀ k, Counts (adjacent n) (exactScore n scale) scale S (rowGoal n) D k ↔
      D≤k ∧ k≤xs.length

theorem Cloud.range (data : Cloud n N S) (pos : 0<scale) :
    Spectrum n N scale S := by
  obtain ⟨xs,h,all⟩ := OptimalSearch.AStar.Tie.range (standard_edges n)
    data.returns data.2.1 pos
  refine ⟨xs,h,?_,all⟩
  obtain ⟨_,opt,out,inj,paths⟩ := data
  have size := count_codes inj (Belt.index_fresh N) xs
    (fun i => (h.2 _).mpr ((paths i).2.mark opt))
  rwa [Belt.index_size,cardinal_distinct h.1] at size

theorem full_range (two : 2≤q) (fit : 256*q≤n) (net : Network n q) :
    ∃ S, Cloud n (multiplicity q) S ∧
      ManhattanGap n (multiplicity q) S ∧ Stops n 1 S (score n) ∧
      ∀ L, 0<L → Spectrum n (multiplicity q) L S ∧
        Contrast n (multiplicity q) L S ∧ Stops n L S (exactScore n L) ∧
        IDADirect n L S := by
  obtain ⟨S,data,a,b,rest⟩ := all_ties two fit net
  exact ⟨S,data,a,b,fun _ pos => ⟨data.range pos,rest _ pos⟩⟩

end Geo
#print axioms Geo.Cloud.range
#print axioms Geo.full_range
