/-
SPDX-License-Identifier: MIT
原始精确值减一在生成检测、大 g 平局时只需一条最短路。
仅把目标前驱改回精确值就对任意平局恢复下界，精确区可扩至立方阶半径。
-/
import GeoRadius
open Parking OptimalSearch Belt.Reversed OptimalSearch.AStar.Early
namespace Geo
set_option maxHeartbeats 1200000
variable {n N r q L b : Nat} {S : Normal n} {H : Normal n → Nat}
    {next : Normal n → List (Normal n)}

def Delayed (n N L : Nat) (S : Normal n) (H : Normal n → Nat) :=
  Searches n N S L H ∧
  ∀ next, Enumerates (RealEdge n) next →
   (∀ mode k st u, Found next H L S (rowGoal n) mode k st u →
     u.g+1=score n S ∧ N≤cardinal (st.history.map AStar.Node.x)) ∧
   ∀ deep, ∃ st u k,
     trial next H L (score n S) S (rowGoal n) deep=some (st,u) ∧
     Found next H L S (rowGoal n) (some deep) k st u

def CheapOutside (n r L : Nat) (S : Normal n) (H : Normal n → Nat) :=
  ∀ v g h, Walk (RealEdge n) S g v → Walk (RealEdge n) v h (rowGoal n) →
    g+h=score n S → r≤h → H v<L*h

theorem CheapOutside.prefix (small : CheapOutside n r L S H)
    {v : Normal n} {g h : Nat} (a : Walk (RealEdge n) S g v)
    (z : Walk (RealEdge n) v h (rowGoal n)) (eq : g+h=score n S) (far : r≤h) :
    Strict (RealEdge n) H L (score n S) S g v := by
  have priced {v : Normal n} {g h : Nat} (a : Walk (RealEdge n) S g v)
      (z : Walk (RealEdge n) v h (rowGoal n)) (eq : g+h=score n S) (far : r≤h) :
      L*g + H v < L*score n S := by
    have := small v g h a z eq far
    rw [←eq,Nat.mul_add]
    omega
  induction a generalizing h with
  | root =>
    apply Strict.root
    simpa only [Nat.mul_zero,Nat.zero_add] using priced .root z eq far
  | snoc a e ih =>
    exact .snoc (ih (Walk.cons e z) (by omega) (by omega)) e (priced (.snoc a e) z eq far)


theorem DistantCloud.delay (data : DistantCloud n N r S) (many : 0<N) (long : 0<r)
    (pos : 0<L) (adm : Admissible (RealEdge n) H L (rowGoal n))
    (last : Last (RealEdge n) (rowGoal n) H L) (small : CheapOutside n r L S H) :
    Delayed n N L S H := by
  have diff := data.unsolved many long
  obtain ⟨_,opt,out,inj,hit⟩ := data
  have paths (i) : ∃ g, Strict (RealEdge n) H L (score n S) S g (out i) := by
    obtain ⟨_,g,_,a,b,e,h⟩ := hit i
    exact ⟨g,small.prefix a b e h⟩
  constructor
  · intro next enum prune
    have run := Relative.via_strict many opt.2 out inj paths ⟨_,opt.1⟩ pos adm next enum prune
    exact ⟨run.1,run.2.2⟩
  intro next enum
  refine ⟨?_,stops enum adm pos opt.1 diff⟩
  intro mode k st u found
  refine ⟨found.shortest enum adm pos opt last,?_⟩
  have seen (i) : out i∈st.history.map AStar.Node.x := by
    obtain ⟨_,p⟩ := paths i
    obtain ⟨v,hv,e,_⟩ := AStar.expanded (found.inv enum) (found.above enum opt last) p
    exact List.mem_map.mpr ⟨v,hv,e⟩
  have count := count_codes inj (Belt.index_fresh N) _ seen
  rwa [Belt.index_size] at count

theorem DistantCloud.cut_exact (data : DistantCloud n N r S) (many : 0<N)
    (one : 1≤b) (small : b<r) (pos : 0<L) :
    Delayed n N L S (cutExact (RealEdge n) (rowGoal n) L b) := by
  apply data.delay many (by omega) pos (cutExact_adm _ _ _ _) (cutExact_last _ _ _ one)
  intro v g h a z eq far
  rw [cutExact,distance_value (suffix data.2.1.2 a z eq)]
  have := cut_error pos (show b<h by omega)
  omega

theorem DistantCloud.cut_md (data : DistantCloud n N r S) (many : 0<N)
    (one : 1≤b) (small : b<r) (pos : 0<L) : Delayed n N L S (cutMD n L b) := by
  apply data.delay many (by omega) pos (cutMD_adm _ _ _) (cutMD_last _ _ one)
  intro v g h a z eq far
  rw [cutMD,score_on_route a z eq]
  have := cut_error pos (show b<h by omega)
  omega

#print axioms DistantCloud.cut_exact
#print axioms DistantCloud.cut_md
end Geo
