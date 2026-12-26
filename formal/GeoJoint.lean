-- SPDX-License-Identifier: MIT
-- 同时交付显式空格坐标、线性搜索端点与所有可取次数。
import GeoIdeal
import GeoTiePriority
import MDAll
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo
open OptimalSearch.AStar.Tie
variable {n N q scale : Nat} {S u : Normal n}

def GapSpectrum (n N scale : Nat) (S : Normal n) : Prop :=
  let D := score n S+2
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

theorem Family.both {r k : Nat} (data : Family n k N r S)
    (pos : 0<scale) :
    GapSpectrum n N scale S := by
  have diff : 0<score n S+2 := by omega
  have ret : Returns (RealEdge n) S (rowGoal n) := by
    intro x j path
    exact ⟨_,(reverse_path path).join data.2.1.1⟩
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
  obtain ⟨_,_,_,out,_,inj,paths⟩ := data
  have pass (i : Fin N) : out i∈xs := by
    obtain ⟨route,_,_⟩ := paths i
    obtain ⟨g,p,rate⟩ := route.2.2.2.2
    exact (a.2 _).mpr ⟨g,score n (out i)+2,p,route.2.2.2.1.1,by omega,by omega⟩
  have size := count_codes inj (Belt.index_fresh N) xs pass
  rwa [Belt.index_size,cardinal_distinct a.1] at size

-- 使用整数不等式表达三次量级，不依赖渐近符号库。
theorem cubic_from (big : 512≤n) {D : Nat}
    (low : depth (n/256)≤D) (high : D≤(n*n-1)*(2*(n-1))+2) :
    n^3≤384^3*D ∧ D≤2*n^3 := by
  let q := n/256
  have h : n≤384*q := by dsimp only [q]; omega
  have a := Nat.mul_le_mul (Nat.mul_le_mul h h) h
  have p : q*q*q≤D :=
    Nat.le_trans (Nat.mul_le_mul_left (q*q) (show q≤4*q+2 by omega)) low
  have f : (384*q)*(384*q)*(384*q)=384^3*(q*q*q) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    ac_rfl
  rw [f] at a
  have b := Nat.mul_le_mul_left (n*n-1) (show 2*(n-1)≤2*n by omega)
  have t : n*n*(2*n)=2*n^3 := by
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]
    ac_rfl
  have c := Nat.mul_le_mul_left n (show 1≤n by omega)
  have g := Nat.add_mul (n*n-1) 1 (2*n)
  rw [show n*n-1+1=n*n by omega,Nat.one_mul,t] at g
  rw [show n^3=n*n*n by rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_one]] at *
  exact ⟨Nat.le_trans a (Nat.mul_le_mul_left _ p),by omega⟩

theorem Family.cost {k r : Nat} (data : Family n k N r S) (many : 0<N) :
    r≤score n S ∧ score n S≤(n*n-1)*(2*(n-1)) := by
  obtain ⟨full,_,_,out,_,_,hit⟩ := data
  obtain ⟨path,far,_⟩ := hit ⟨0,many⟩
  obtain ⟨_,_,eq⟩ := path.2.2.2.2
  exact ⟨by omega,score_ceiling full⟩

theorem converges (big : 512≤n) :
    let q := n/256
    let N := Belt.fact q ^ q
    2^(inputBits n)≤N^6193152 ∧
    ∃ S, let D := score n S+2
         Family n 1 N (depth q) S ∧ Marked n q S ∧
         (n^3≤384^3*D ∧ D≤2*n^3) ∧
         StandardMD.Complete S D 1 ∧ Forced n N 1 D S (score n) ∧
         ∀ L, 0<L → GapSpectrum n N L S ∧
           ∀ b, b≤depth q+1 → Forced n N L D S (careful n L b) := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  obtain ⟨S,data,m⟩ := (Patch.singleGate two fit).localize.marked two fit (by decide)
  have many := positive (n/256)
  obtain ⟨a,b⟩ := data.cost many
  have e := data.2.1
  obtain ⟨r,d⟩ := StandardMD.complete e
  have one : r=1 := by have := d.2.1; omega
  subst r
  refine ⟨bit_growth big,S,data,m,cubic_from big (by omega) (by omega),
    d,data.plain many,fun L pos => ⟨data.both pos,fun _ => data.ideal many pos⟩⟩

end Geo
#print axioms Geo.converges

