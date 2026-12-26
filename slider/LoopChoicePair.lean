-- SPDX-License-Identifier: MIT
import LoopChoiceBands

/-!
若两个取值只在相邻两列不同，右移环在前一列相交，
在这两列分开，在后一列重新汇合。本文件也涵盖 c=0、c=n-2 和 n=3。
-/
namespace LoopLock.Choice
variable {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
    {x : (I → Bool) → Int → Int → Int} {d : Int}

/-- 长度至多二的位移在 n≥3 时不能与零同余。 -/
theorem short_gap {a b : Int} (big : 3≤n) (lo : a<b) (hi : b≤a+2) :
    a%n≠b%n := by
  intro eq
  have same := add_congr eq (-a)
  have strong := canonical_eq (a:=a + -a) (b:=b + -a) (by omega) (by omega) same
  omega

namespace Spec

theorem split_at (h : Spec n rows cols ρ c x) (i : I) (u v : I → Bool)
    (ne : u i≠v i) (d : Int) :
    x u (ρ i) d≠x v (ρ i) d ↔ d%n=c i ∨ d%n=c i+1 := by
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
    (ne : u i≠v i) (atPair : d=c i ∨ d=c i+1) :
    x u (ρ i) d ≠ x v (ρ i) d := by
  have pos := h.places i
  apply (h.split_at i u v ne _).mpr
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact atPair

theorem away (h : Spec n rows cols ρ c x) (i : I) (u v : I → Bool)
    (a : d%n≠c i) (b : d%n≠c i+1) :
    lane n (x u) (ρ i) d=lane n (x v) (ρ i) d := by
  apply (h.lane_inj u v (h.owned i) d).mpr
  by_cases eq : u i=v i
  · rw [h.localBit i u v eq]
  exact Classical.byContradiction fun diff =>
    ((h.split_at i u v eq d).mp diff).elim a b

theorem before (h : Spec n rows cols ρ c x) (i : I) (u v : I → Bool) :
    lane n (x u) (ρ i) (c i-1)=lane n (x v) (ρ i) (c i-1) := by
  have l := h.places i
  apply h.away i u v
  · exact fun e => short_gap (a:=c i-1) (b:=c i) h.large (by omega) (by omega)
      (e.trans (Int.emod_eq_of_lt (by omega) (by omega)).symm)
  exact fun e => short_gap (a:=c i-1) (b:=c i+1) h.large (by omega) (by omega)
    (e.trans (Int.emod_eq_of_lt (by omega) (by omega)).symm)

theorem after (h : Spec n rows cols ρ c x) (i : I) (u v : I → Bool) :
    lane n (x u) (ρ i) (c i+1+1)=lane n (x v) (ρ i) (c i+1+1) := by
  have l := h.places i
  apply h.away i u v
  · exact fun e => short_gap (a:=c i) (b:=c i+1+1) h.large (by omega) (by omega)
      ((Int.emod_eq_of_lt (by omega) (by omega)).trans e.symm)
  exact fun e => short_gap (a:=c i+1) (b:=c i+1+1) h.large (by omega) (by omega)
    ((Int.emod_eq_of_lt (by omega) (by omega)).trans e.symm)

theorem first (h : Spec n rows cols ρ c x) (i : I) (w : I → Bool) :
    puzzle n rows (x w) (lane n (x w) (ρ i) (c i-1))=lane n (x w) (ρ i) (c i) := by
  rw [h.advance w (h.owned i),show c i-1+1=c i by omega]

theorem identifies (h : Spec n rows cols ρ c x) : Identifies n rows x := by
  intro w v agree
  funext i
  have seen := agree _ (h.inner w (ρ i) (c i-1))
  rw [h.first i w,h.before i w v,h.first i v] at seen
  exact Classical.byContradiction fun ne =>
    h.different i w v ne (.inl rfl) ((h.lane_inj w v (h.owned i) _).mp seen)

#print axioms split_at
#print axioms before
#print axioms after
#print axioms identifies

end Spec

end LoopLock.Choice
