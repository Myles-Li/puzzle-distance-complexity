-- SPDX-License-Identifier: MIT
-- 同一最短路指数族，目标优先与否的两条整数谱、目标优先的饱和曲线及端点差一上界。
import GeoGuardBound
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo
open OptimalSearch.AStar.Tie
variable {n N q scale : Nat} {S u : Normal n}

def TwinSpectrum (n N scale : Nat) (S : Normal n) : Prop :=
  let D := score n S
  let t := rowGoal n
  let h := exactScore n scale
  let f := guardProfile (adjacent n) h scale S t D
  ∃ xs ys, FarList (RealEdge n) S t D xs ∧ IntervalList (RealEdge n) S t D ys ∧
    N≤xs.length ∧ xs.length+1≤ys.length ∧ ys.length≤xs.length+2 ∧
    (∀ k, GuardCount (adjacent n) h scale S t D k ↔ D≤k ∧ k≤xs.length+1) ∧
    (∀ k, Counts (adjacent n) h scale S t D k ↔ D≤k ∧ k≤ys.length) ∧
    f 0=D ∧ UnitRises f xs.length ∧
    (∀ i, f i=profile (adjacent n) h scale S t D (min i xs.length)) ∧
    (∀ i, xs.length≤i → f i=xs.length+1)

theorem DistantCloud.both {r : Nat} (data : DistantCloud n N r S)
    (many : 0<N) (far : 2≤r) (pos : 0<scale) :
    TwinSpectrum n N scale S := by
  have cloud := data.cloud (by omega)
  have diff := cloud.positive many
  have ret := cloud.returns
  have enum := standard_edges n
  have exact := data.2.1
  obtain ⟨xs,a,guarded⟩ := guard_range enum ret exact pos diff
  obtain ⟨ys,b,ung⟩ := OptimalSearch.AStar.Tie.range enum ret exact pos
  obtain ⟨zs,c,start,rise,same,last⟩ := guard_curve enum ret exact pos diff
  have eq : zs.length=xs.length := Nat.le_antisymm
    (length_le c.1 (fun x hit => (a.2 x).mpr ((c.2 x).mp hit)))
    (length_le a.1 (fun x hit => (c.2 x).mpr ((a.2 x).mp hit)))
  rw [eq] at rise same last
  obtain ⟨lo,hi⟩ := count_neighbors exact diff a b
  refine ⟨xs,ys,a,b,?_,lo,hi,guarded,ung,start,rise,same,last⟩
  obtain ⟨_,_,out,inj,paths⟩ := data
  have pass (i : Fin N) : out i∈xs := by
    obtain ⟨_,g,h,p,q,e,long⟩ := paths i
    exact (a.2 _).mpr ⟨g,h,p,q,e,by omega⟩
  have size := count_codes inj (Belt.index_fresh N) xs pass
  rwa [Belt.index_size,cardinal_distinct a.1] at size

theorem all_priorities (big : 512≤n) :
    let q := n/256
    let N := Belt.fact q ^ q
    0<N ∧ 2^(inputBits n)≤N^6193152 ∧
      ∃ S : Normal n, DistantCloud n N (depth q) S ∧
        (depth q≤score n S ∧ score n S≤(n*n-1)*(2*(n-1))) ∧ AllPolicies n N S ∧
        ∀ L, 0<L → TwinSpectrum n N L S := by
  obtain ⟨many,large,S,data,cost,all⟩ := all_scales big
  have two : 2≤n/256 := by omega
  exact ⟨many,large,S,data,cost,all,fun _ pos => data.both many (depth_long two) pos⟩

end Geo
#print axioms Geo.all_priorities
