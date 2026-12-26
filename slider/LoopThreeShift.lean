-- SPDX-License-Identifier: MIT
import LoopThreeBands
import LoopThreePoint

/-!
单列改动。只需公共前驱、公共后继及两条分支。首末列沿模 n 回绕。
-/
namespace LoopLock.ThreeWay
variable {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
    {x : (I → Bool) → Int → Int → Int} {d : Int}

namespace Spec

theorem split_at (h : Spec n rows cols ρ c x) (i : I) (u v : I → Bool)
    (ne : u i≠v i) (d : Int) :
    x u (ρ i) d≠x v (ρ i) d ↔ d%n=c i := by
  have big : 0<n := by have := h.large; omega
  have cmp := h.differs i (d%n) (Int.emod_nonneg _ (Int.ne_of_gt big))
    (Int.emod_lt_of_pos _ big)
  rw [h.cycle (off I) (ρ i) d,h.cycle (on I) (ρ i) d] at cmp
  cases hu : u i <;> cases hv : v i
  · exact False.elim (ne (hu.trans hv.symm))
  · rw [h.localBit i u (off I) hu,h.localBit i v (on I) hv]
    exact cmp
  · rw [h.localBit i u (on I) hu,h.localBit i v (off I) hv]
    exact Iff.trans ⟨Ne.symm,Ne.symm⟩ cmp
  exact False.elim (ne (hu.trans hv.symm))

theorem different (h : Spec n rows cols ρ c x) (i : I) (u v : I → Bool)
    (ne : u i≠v i) : x u (ρ i) (c i) ≠ x v (ρ i) (c i) :=
  (h.split_at i u v ne _).mpr (Int.emod_eq_of_lt (h.places i).1 (h.places i).2)

theorem away (h : Spec n rows cols ρ c x) (i : I) (u v : I → Bool)
    (miss : d%n≠c i) : lane n (x u) (ρ i) d=lane n (x v) (ρ i) d := by
  apply (h.lane_inj u v (h.owned i) d).mpr
  by_cases eq : u i=v i
  · rw [h.localBit i u v eq]
  exact Classical.byContradiction fun diff => miss ((h.split_at i u v eq d).mp diff)

theorem before (h : Spec n rows cols ρ c x) (i : I) (u v : I → Bool) :
    lane n (x u) (ρ i) (c i-1)=lane n (x v) (ρ i) (c i-1) := by
  apply h.away i u v
  exact fun e => Choice.short_gap (a:=c i-1) (b:=c i) h.large (by omega) (by omega)
    (e.trans (Int.emod_eq_of_lt (h.places i).1 (h.places i).2).symm)

theorem after (h : Spec n rows cols ρ c x) (i : I) (u v : I → Bool) :
    lane n (x u) (ρ i) (c i+1)=lane n (x v) (ρ i) (c i+1) := by
  apply h.away i u v
  exact fun e => Choice.short_gap (a:=c i) (b:=c i+1) h.large (by omega) (by omega)
    ((Int.emod_eq_of_lt (h.places i).1 (h.places i).2).trans e.symm)

theorem first (h : Spec n rows cols ρ c x) (i : I) (w : I → Bool) :
    puzzle n rows (x w) (lane n (x w) (ρ i) (c i-1))=lane n (x w) (ρ i) (c i) := by
  rw [h.advance w (h.owned i),show c i-1+1=c i by omega]

theorem identifies (h : Spec n rows cols ρ c x) : Identifies n rows x := by
  intro w v agree
  funext i
  have seen := agree _ (h.inner w (ρ i) (c i-1))
  rw [h.first i w,h.before i w v,h.first i v] at seen
  exact Classical.byContradiction fun ne =>
    h.different i w v ne ((h.lane_inj w v (h.owned i) _).mp seen)

#print axioms split_at
#print axioms before
#print axioms after
#print axioms identifies

end Spec

end LoopLock.ThreeWay
