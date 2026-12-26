-- SPDX-License-Identifier: MIT
-- 线性比较只需在单取和双取之间正确。删去一个最小系数，全部余项相差不超过两倍。
import CutPull
set_option maxHeartbeats 1200000
namespace LiteralLength
variable {F G : Field} {i j n r s u : Nat} {C : Nat → Int} {a b : Int}

def Separates (C : Nat → Int) (r : Nat) :=
  ∀ i j k, i<r → j<r → k<r → j≠k → C i<C j+C k

theorem minimum (C : Nat → Int) (hr : 0<r) :
    ∃ i, i<r ∧ ∀ j, j<r → C i≤C j := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases big : 0<r
    · obtain ⟨i,hi,q⟩ := ih big
      by_cases lt : C i≤C r
      · refine ⟨i,by omega,?_⟩
        intro j hj
        rcases Nat.lt_or_ge j r with a|b
        · exact q j a
        rw [show j=r by omega]; exact lt
      refine ⟨r,by omega,?_⟩
      intro j hj
      rcases Nat.lt_or_ge j r with a|b
      · have := q j a;omega
      rw [show j=r by omega];exact Int.le_refl _
    refine ⟨0,by omega,?_⟩
    intro j hj
    rw [show j=0 by omega];exact Int.le_refl _

theorem Separates.select (p : Separates C r) (hr : 2≤r) :
    ∃ h H, h<r ∧ 0<H ∧ ∀ i, i<r → i≠h → H≤2*(C i).natAbs ∧ (C i).natAbs≤H := by
  obtain ⟨h,hh,low⟩ := minimum C (by omega : 0<r)
  obtain ⟨z,hz,high⟩ := minimum (fun i => -C i) (by omega : 0<r)
  have pos (i : Nat) (hi : i<r) : 0<C i := by
    by_cases q : i=0
    · have := p 1 1 i (by omega) (by omega) hi (by omega);omega
    have := p 0 0 i (by omega) (by omega) hi (by omega);omega
  have pp := pos z hz
  refine ⟨h,(C z).natAbs,hh,by omega,?_⟩
  intro i hi ne
  have l := low i hi
  have u := high i hi
  have e := p z i h hz hi hh ne
  have t := pos i hi
  omega

theorem linear (p : Separates (score F G s u a b) r) (ord : Ordered F s r)
    (nz : b≠0) (hr : 2≤r) :
    (r-5)*(r-4)≤64*(s+u) := by
  obtain ⟨h,H,_,pos,cut⟩ := p.select hr
  have rel := skip_inj (r-1) h
  have sort := ord.pullback (f:=skip h) (n:=r-1)
    (fun _ _ x _ => skip_grows h x) (fun _ x => (skip_ok h x).1)
  have ok (i : Nat) (hi : i<r-1) :
      H≤2*(score (pull (r-1) (skip h) F) (pull (r-1) (skip h) G) s u a b i).natAbs ∧
      (score (pull (r-1) (skip h) F) (pull (r-1) (skip h) G) s u a b i).natAbs≤H := by
    rw [score_pull rel hi]
    exact cut _ (skip_ok h hi).1 (skip_ok h hi).2
  exact quadratic nz pos (fun i hi => leading_on (sort.1 i hi))
    (fun _ _ hi h => sort.jump hi h) (fun i hi => (ok i hi).1) (fun i hi => (ok i hi).2)

end LiteralLength
#print axioms LiteralLength.linear
