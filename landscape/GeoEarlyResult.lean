/-
SPDX-License-Identifier: MIT
标准行序盘，生成目标检测。对同一个起点、任意后继表、任意整数尺度，
给出原始减一估价的深浅平局分离，以及球内精确的全平局下界。
-/
import GeoEarlyHard
import GeoRibbon
open Parking OptimalSearch Belt.Reversed OptimalSearch.AStar.Early
namespace Geo
set_option maxHeartbeats 1200000
variable {n N r q L : Nat} {S : Normal n}

def Generation (n N L : Nat) (S : Normal n) :=
  let E := RealEdge (T:=Number n) n
  let t := rowGoal n
  let H := tight E t L
  let D := score n S
  ∀ next, Enumerates E next →
    (∀ deep, ∃ st u k, trial next H L D S t deep=some (st,u) ∧
        Found next H L S t (some deep) k st u) ∧
    (∀ mode k st u, Found next H L S t mode k st u → u.g+1=D) ∧
    (∀ k st u, Found next H L S t (some true) k st u →
      k+1=D ∧ u.g+1=D ∧ AStar.Tie.Chain E S (u::st.history) ⟨t,D⟩ ∧
      cardinal (st.history.map AStar.Node.x)=k ∧ cardinal (log st u)=D) ∧
    (∀ k st u, Found next H L S t (some false) k st u →
      N≤cardinal (st.history.map AStar.Node.x))

theorem DistantCloud.generation (data : DistantCloud n N r S)
    (many : 0<N) (long : 2≤r) (pos : 0<L) : Generation n N L S := by
  have diff := data.unsolved many (by omega)
  have ret := (data.cloud (by omega)).returns
  have opt := data.2.1
  intro next enum
  refine ⟨stops enum (tight_below _ _ pos).admissible pos opt.1 diff,
    fun _ _ _ _ found => found.tight_optimal enum ret pos opt,
    fun _ _ _ found => found.fast enum ret pos opt,?_⟩
  intro k st u found
  obtain ⟨_,_,M,inj,hit⟩ := data
  have exactFound := found.shift enum (tight_shift ret pos)
  have seen (i) : M i∈st.history.map AStar.Node.x := by
    obtain ⟨_,g,h,a,b,e,far⟩ := hit i
    obtain ⟨v,hv,same,_⟩ := exactFound.shallow enum
      (AStar.Tie.admissible_exact _ _ _) opt (exact_last _ _ _) a b (Nat.le_of_eq e) (by omega)
    exact List.mem_map.mpr ⟨v,hv,same⟩
  have count := count_codes inj (Belt.index_fresh N) _ seen
  rwa [Belt.index_size] at count


def RadiusCases (n N r L : Nat) (S : Normal n) :=
  let E := RealEdge (T:=Number n) n
  let t := rowGoal n
  ∀ b, 1≤b → b<r →
    let T := cutExact E t L b
    let M := cutMD n L b
    (∀ v w, E v w → T v ≤ T w+L) ∧
    (∀ v w, E v w → M v ≤ M w+L) ∧
    (∀ v d, Exact E v t d → (d≤b → T v=L*d) ∧ (b<d → T v+1=L*d)) ∧
    Delayed n N L S T ∧ Delayed n N L S M

theorem DistantCloud.radii (data : DistantCloud n N r S) (many : 0<N) (pos : 0<L) :
    RadiusCases n N r L S := by
  intro b one small
  refine ⟨cutExact_lip (fun _ _ e => edge_rev e) _ _ _,cutMD_lip _ _ _,?_,
    data.cut_exact many one small pos,data.cut_md many one small pos⟩
  intro v d opt
  simp only [cutExact,distance_value opt]
  exact ⟨fun near => by rw [cut,if_pos near],cut_error pos⟩

theorem first_generation (big : 512≤n) :
    let q := n/256
    let N := multiplicity q
    let R := (q*q)*(4*q+2)
    2^(inputBits n)≤N^6193152 ∧ 2≤R ∧
    ∃ S : Normal n, DistantCloud n N R S ∧ Hard n N S ∧
      R≤score n S ∧ score n S≤(n*n-1)*(2*(n-1)) ∧
      ∀ L, 0<L → Generation n N L S ∧ RadiusCases n N R L S := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  have long := depth_long two
  have many := positive (n/256)
  obtain ⟨S,data⟩ := distant two fit (routes two fit)
  exact ⟨bit_growth big,long,S,data,(data.cloud (by omega)).hard many,
    (data.range many).1,(data.range many).2,
    fun _ pos => ⟨data.generation many long pos,data.radii many pos⟩⟩

#print axioms first_generation
#print axioms DistantCloud.generation
#print axioms DistantCloud.radii
end Geo
