-- SPDX-License-Identifier: MIT
import GeoWithGap
import GeoEarlyHard
import GeoSingle
/-!
即使已经知道一个最短解，按下界逐点排除改进仍须访问指数多个状态。
一致估价只需在选中截面严格低估。也纳入产生目标时即停的变体。
-/
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.AStar.Early
namespace Geo
set_option maxHeartbeats 950000

variable {n N L D k r b q : Nat} {S u : Normal n} {H : Normal n → Nat}
def EarlyRuns (n N L D : Nat) (S : Normal n) (H : Normal n → Nat) :=
  ∀ next, Enumerates (RealEdge n) next →
   (∀ mode k st u, Found next H L S (rowGoal n) mode k st u →
     u.g+1=D ∧ N≤cardinal (st.history.map AStar.Node.x)) ∧
   ∀ deep, ∃ st u k,
     trial next H L D S (rowGoal n) deep=some (st,u) ∧
     Found next H L S (rowGoal n) (some deep) k st u

def Forced (n N L D : Nat) (S : Normal n) (H : Normal n → Nat) :=
  Searches n N S L H ∧ EarlyRuns n N L D S H

def Smooth (n L : Nat) (H : Normal n → Nat) :=
  ∀ x y, RealEdge n x y → H x≤H y+L

theorem strict_back {g : Nat} (walk : Walk (RealEdge n) S g u)
    (lip : Smooth n L H) (cheap : L*g+H u<L*D) :
    Strict (RealEdge n) H L D S g u := by
  induction walk with
  | root => exact .root (by simpa using cheap)
  | snoc _ e ih =>
    have := lip _ _ e
    refine .snoc (ih ?_) e cheap
    rw [Nat.mul_succ] at cheap
    omega

theorem force_strict (many : 0<N) (pos : 0<L) (diff : S≠rowGoal n)
    (opt : Exact (RealEdge n) S (rowGoal n) D) (adm : Admissible (RealEdge n) H L (rowGoal n))
    (last : Last (RealEdge n) (rowGoal n) H L)
    (out : Fin N → Normal n) (inj : ∀ i j, out i=out j → i=j)
    (paths : ∀ i, ∃ g, Strict (RealEdge n) H L D S g (out i)) :
    Forced n N L D S H := by
  constructor
  · intro next enum prune
    have run := Relative.via_strict many opt.2 out inj paths ⟨_,opt.1⟩ pos adm next enum prune
    exact ⟨run.1,run.2.2⟩
  intro next enum
  refine ⟨?_,stops enum adm pos opt.1 diff⟩
  intro mode m st u found
  refine ⟨found.shortest enum adm pos opt last,?_⟩
  have seen (i) : out i∈st.history.map AStar.Node.x := by
    obtain ⟨_,p⟩ := paths i
    obtain ⟨v,hv,e,_⟩ := AStar.expanded (found.inv enum) (found.above enum opt last) p
    exact List.mem_map.mpr ⟨v,hv,e⟩
  have count := count_codes inj (Belt.index_fresh N) _ seen
  rwa [Belt.index_size] at count

theorem Family.away (data : Family n k N r S) : S≠rowGoal n :=
  fun eq => Nat.not_succ_le_zero _ (data.2.1.2 0 (by rw [eq]; exact .root))

theorem Family.force (data : Family n k N r S) (many : 0<N) (pos : 0<L)
    (adm : Admissible (RealEdge n) H L (rowGoal n)) (lip : Smooth n L H)
    (last : Last (RealEdge n) (rowGoal n) H L)
    (cheap : ∀ v, Route n S v → r≤score n v → H v<L*(score n v+2)) :
    Forced n N L (score n S+2) S H := by
  have diff := data.away
  obtain ⟨_,opt,_,out,_,inj,hit⟩ := data
  apply force_strict many pos diff opt adm last out inj
  intro i
  obtain ⟨route,far,_⟩ := hit i
  obtain ⟨g,walk,rate⟩ := route.2.2.2.2
  have low := cheap _ route far
  refine ⟨g,strict_back walk lip ?_⟩
  rw [←rate,Nat.add_assoc,Nat.mul_add L g]
  exact Nat.add_lt_add_left low _

theorem Family.plain (data : Family n k N r S) (many : 0<N) :
    Forced n N 1 (score n S+2) S (score n) := by
  apply data.force many (by decide)
  · intro v k w; simpa using score_le w
  · exact fun _ _ => score_step
  · exact fun v _ e => score_positive v e
  intro v _ _
  rw [Nat.one_mul]; omega

theorem exact_gap (big : 512≤n) :
    let q := n/256
    let N := Belt.fact q ^ q
    ∃ S, Family n 1 N (depth q) S ∧ Forced n N 1 (score n S+2) S (score n) := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  obtain ⟨S,d⟩ := (Patch.singleGate two fit).family two fit (by decide)
  exact ⟨S,d,d.plain (positive _)⟩

#print axioms Family.force
#print axioms exact_gap
end Geo
