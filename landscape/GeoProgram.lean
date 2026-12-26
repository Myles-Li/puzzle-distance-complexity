/-
SPDX-License-Identifier: MIT
从最短路区间的大小导出真实记录计数。仅在最短路上严格低估就足够。
同时给出减一截零的曼哈顿和，它完全可执行，不用预先求真实距离。
-/
import GeoStrict
open Parking OptimalSearch Belt.Reversed
namespace Geo
set_option maxHeartbeats 1200000
variable {n N L : Nat} {S : Normal n} {H : Normal n → Nat}

def Searches (n N : Nat) (S : Normal n) (L : Nat) (H : Normal n → Nat) :=
  ∀ next, Enumerates (RealEdge n) next → ∀ prune,
    EveryRun (RealEdge n) next H L S (rowGoal n) prune N ∧
      ∀ d, Exact (RealEdge n) S (rowGoal n) d →
        VerifyRuns next H L S (rowGoal n) d prune N

theorem on_standard (run : Searches n N S L H) (prune : Bool) :
    EveryRun (RealEdge n) (adjacent n) H L S (rowGoal n) prune N ∧
      ∀ d, Exact (RealEdge n) S (rowGoal n) d →
        VerifyRuns (adjacent n) H L S (rowGoal n) d prune N :=
  run _ (standard_edges n) prune

theorem Cloud.searches (data : Cloud n N S) (many : 0<N) (positive : 0<L)
    (adm : Admissible (RealEdge n) H L (rowGoal n))
    (cheap : Along (RealEdge n) S (rowGoal n) H L (score n S)) :
    Searches n N S L H := by
  obtain ⟨_,opt,M,inj,hit⟩ := data
  have small (i) : ∃ g, Strict (RealEdge n) H L (score n S) S g (M i) := by
    obtain ⟨g,_,a,b,same,long⟩ := (hit i).2
    exact ⟨g,cheap.path a b same long⟩
  intro next enum prune
  have runs := Relative.via_strict many opt.2 M inj small ⟨_,opt.1⟩ positive adm next enum prune
  exact ⟨runs.1,runs.2.2⟩

theorem Cloud.below (data : Cloud n N S) (many : 0<N) (positive : 0<L)
    (low : Below (RealEdge n) (rowGoal n) H L) : Searches n N S L H :=
  data.searches many positive low.admissible (low.route data.2.1)

def discountedMD (n L : Nat) := minusOne L (score n)

theorem md_consistent (n L : Nat) : ∀ u v, RealEdge n u v →
    discountedMD n L u ≤ discountedMD n L v + L :=
  fun _ _ e => minusOne_lip _ _ (score_step e)

theorem md_below (n : Nat) (positive : 0<L) :
    Below (RealEdge n) (rowGoal n) (discountedMD n L) L := by
  unfold discountedMD minusOne
  constructor
  · simp [zero_score]
  · intro v h opt pos
    dsimp only
    have := Nat.mul_le_mul_left L (score_le opt.1)
    have := Nat.mul_pos positive pos
    omega

theorem md_on_geodesic {g h : Nat} {v : Normal n} (positive : 0<L)
    (a : Walk (RealEdge n) S g v) (b : Walk (RealEdge n) v h (rowGoal n))
    (eq : g+h=score n S) (long : 0<h) :
    discountedMD n L v+1=L*h := by
  have gain := Nat.mul_pos positive long
  unfold discountedMD minusOne
  rw [score_on_route a b eq]
  omega


-- 统一保留任意后继顺序的版本和实际四向后继程序。
def Examples (n N : Nat) (S : Normal n) (L : Nat) :=
  let E := RealEdge (T:=Number n) n
  let t := rowGoal n
  let H := tight E t L
  let M := discountedMD n L
  Below E t H L ∧ (∀ x y, E x y → H x≤H y+L) ∧
  (∀ x d, Exact E x t d → 0<d → H x+1=L*d) ∧
  (∀ G, Below E t G L → ∀ x d, Walk E x d t → G x≤H x) ∧
  Below E t M L ∧ (∀ x y, E x y → M x≤M y+L) ∧
  (∀ v g h, Walk E S g v → Walk E v h t → g+h=score n S → 0<h → M v+1=L*h) ∧
  Searches n N S L H ∧ Searches n N S L M ∧
  ∀ prune,
    EveryRun E (adjacent n) H L S t prune N ∧
    VerifyRuns (adjacent n) H L S t (score n S) prune N ∧
    EveryRun E (adjacent n) M L S t prune N ∧
    VerifyRuns (adjacent n) M L S t (score n S) prune N

theorem Cloud.examples (data : Cloud n N S) (many : 0<N) (positive : 0<L) :
    Examples n N S L := by
  have top := tight_below (RealEdge n) (rowGoal n) positive
  have low := md_below n positive
  have x := data.below many positive top
  have y := data.below many positive low
  refine ⟨top,tight_consistent (fun _ _ e => edge_rev e) _ _,
    fun _ _ opt pos => tight_error positive opt pos,
    fun _ h _ _ w => tight_greatest h w,
    low,md_consistent n L,fun _ _ _ => md_on_geodesic positive,x,y,?_⟩
  intro prune
  have a := on_standard x prune
  have b := on_standard y prune
  exact ⟨a.1,a.2 _ data.2.1,b.1,b.2 _ data.2.1⟩


def Hard (n N : Nat) (S : Normal n) :=
  Cloud n N S ∧
  (∀ L H, 0<L → Admissible (RealEdge n) H L (rowGoal n) →
    Along (RealEdge n) S (rowGoal n) H L (score n S) → Searches n N S L H) ∧
  (∀ L H, 0<L → Below (RealEdge n) (rowGoal n) H L → Searches n N S L H) ∧
  ∀ L, 0<L → Examples n N S L

theorem Cloud.hard (data : Cloud n N S) (many : 0<N) : Hard n N S :=
  ⟨data,fun _ _ => data.searches many,fun _ _ => data.below many,fun _ => data.examples many⟩

theorem program (two : 2≤q) (fit : 256*q≤n) (net : Network n q) :
    ∃ S, Hard n (multiplicity q) S := by
  obtain ⟨S,data⟩ := cloud two fit net
  exact ⟨S,data.hard (positive _)⟩

#print axioms Cloud.searches
#print axioms Cloud.examples
#print axioms program
end Geo
