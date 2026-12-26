/-
SPDX-License-Identifier: MIT
同一最短路区间的所有编码盘离目标至少 q²(4q+2) 步。
精确半径外才低估的估价，由此仍须展开指数多个不同盘。
-/
import GeoLedger
import GeoTieBoard
import GeoResult
open Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo
set_option maxHeartbeats 1200000
variable {n q N r : Nat} {S u : Normal n}

def depth (q : Nat) := (q*q)*(4*q+2)

theorem depth_long (two : 2≤q) : 2≤depth q := by
  have high := Nat.mul_le_mul two two
  exact Nat.le_trans (show 2≤q*q by omega) (Nat.le_mul_of_pos_right _ (by omega))

def DistantCloud (n N r : Nat) (S : Normal n) :=
  Filled n S ∧ Exact (RealEdge n) S (rowGoal n) (score n S) ∧
  ∃ M : Fin N → Normal n, (∀ i j, M i=M j → i=j) ∧
    ∀ i, Filled n (M i) ∧ ∃ g h, Walk (RealEdge n) S g (M i) ∧
      Walk (RealEdge n) (M i) h (rowGoal n) ∧ g+h=score n S ∧ r≤h

theorem DistantCloud.cloud (data : DistantCloud n N r S) (pos : 0<r) : Cloud n N S := by
  obtain ⟨solid,opt,M,inj,hit⟩ := data
  refine ⟨solid,opt,M,inj,?_⟩
  intro i
  obtain ⟨ok,g,h,a,b,e,c⟩ := hit i
  exact ⟨ok,g,h,a,b,e,by omega⟩

theorem DistantCloud.range (data : DistantCloud n N r S) (many : 0<N) :
    r≤score n S ∧ score n S≤(n*n-1)*(2*(n-1)) := by
  obtain ⟨solid,_,M,_,hit⟩ := data
  obtain ⟨_,_,_,_,_,e,c⟩ := hit ⟨0,many⟩
  exact ⟨by omega,score_ceiling solid⟩

theorem DistantCloud.unsolved (data : DistantCloud n N r S) (many : 0<N) (positive : 0<r) :
    S≠rowGoal n := by
  intro solved
  have low := (data.range many).1
  rw [solved,zero_score] at low
  omega

theorem distant (two : 2≤q) (fit : 256*q≤n) (net : Network n q) :
    ∃ S, DistantCloud n (multiplicity q) (depth q) S := by
  obtain ⟨stop,out,paths⟩ := net
  let S := imageBoard n stop out
  have one (k : Fin (multiplicity q)) :
      ∃ u, Filled n S ∧ Filled n u ∧ Geodesic n S u ∧ Readable n q (layers q k) u := by
    obtain ⟨mid,f,g,a,b,off,eq,cost,read⟩ := paths (layers q k)
    obtain ⟨solid,ok,w⟩ := exact_link (n:=n) (by omega) a b off eq cost
    refine ⟨imageBoard n mid f,solid,ok,w,?_⟩
    intro j hj i v hv
    change (f ((rowGoal n).1 v)).pos=_
    rw [hv]
    exact read j hj i
  obtain ⟨M,real⟩ := Classical.axiomOfChoice one
  obtain ⟨solved,_,⟨g,h,a,b,same,_⟩,_⟩ := real ⟨0,positive q⟩
  refine ⟨S,solved,⟨?_,fun _ w => score_le w⟩,M,?_,?_⟩
  · rw [←same]
    exact a.join b
  · intro i j eq
    have read := (real i).2.2.2
    rw [eq] at read
    exact distinguish two fit read (real j).2.2.2
  · intro i
    obtain ⟨_,valid,⟨g',h',l,z,e,_⟩,read⟩ := real i
    refine ⟨valid,g',h',l,z,e,?_⟩
    rw [←score_on_route l z e]
    exact readable_score two fit read

#print axioms distant
end Geo
