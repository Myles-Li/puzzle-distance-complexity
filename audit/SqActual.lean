-- SPDX-License-Identifier: MIT
-- 直接接本地已证的真实滑块半径。允许 K n^(5/2) 误差，因此无需使用外部精细上界。
import SqFinal
import PuzzleSizes
import models.FreightFinal
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace SquareProjection
open SharedLine
open WeightProjection (Bits Binary GapGate Projected)
open SizeGate (slider)

variable {m r n t : Nat} {x : Bits}

theorem actual_radius (n : Nat) (hn : 5≤n) :
    n^3≤slider n+3*n+2 ∧ (slider n-n^3)^2≤Freight.K^2*n^5 := by
  obtain ⟨d,_,uniq,lo,hi⟩ := Freight.worst_goal hn
  rw [uniq (slider n) (SizeGate.slider_spec n (by omega)).1]
  exact ⟨lo,hi⟩

private theorem sq_le {a b : Nat} (h : a^2≤b^2) : a≤b := by
  apply Nat.le_of_not_gt
  intro bad
  rw [Nat.pow_two,Nat.pow_two] at h
  have strict := Nat.mul_lt_mul_of_pos_left bad (show 0<a by omega)
  exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b (Nat.le_of_lt bad)) strict) h

theorem compare_freight (r : Nat) (hx : Binary m x) :
    Freight.K^2*(dim m r x)^5≤(U m r)^2 := by
  have maxK : Freight.K^2≤2^88 := by decide
  have grow := Nat.pow_le_pow_left (Nat.le_of_lt (dim_window r hx).2.1) 5
  refine Nat.le_trans (Nat.mul_le_mul maxK grow) ?_
  rw [←Nat.pow_mul,←Nat.pow_add,(top_shape m r).2,←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have := posTop m r
  have := gapTop m r
  omega

theorem actual_ok (r : Nat) (hx : Binary m x) :
    let n := dim m r x
    n^3≤slider n+U m r ∧ slider n≤n^3+U m r := by
  have large := (dim_window r hx).1
  obtain ⟨lo,hi⟩ := actual_radius (dim m r x) (by omega)
  have top := sq_le (Nat.le_trans hi (compare_freight r hx))
  have low := (error_small r hx).1
  dsimp only
  omega

theorem actual_answer (r t : Nat) (hx : Binary m x) :
    let n := dim m r x
    let k := threshold m r t x
    (total m x≤t → slider n+U m r≤k) ∧
    (t<total m x → k+U m r≤slider n) ∧
    (slider n≤k ↔ total m x≤t) := by
  obtain ⟨lo,hi⟩ := actual_ok r hx
  exact CubeGap.project _ _ _ _ _ _ t _ _ (split_products m r x)
    (pow_pos m r _) (tail_le r hx) lo hi

theorem slider_projection (ht : t<m) (hr : 1≤r) :
    Projected m (4*top m r+3) (query m r t) ∧ ∀ x, Binary m x →
    GapGate slider r (query m r t x) ∧
    (SizeGate.Gate (SizeGate.threshold slider) .binary (query m r t x) ↔ total m x≤t) := by
  refine ⟨wires r ht,?_⟩
  intro x hx
  obtain ⟨small,large,e⟩ := actual_answer r t hx
  have lo := (dim_window r hx).1
  constructor
  · refine ⟨dim m r x,threshold m r t x,lo,rfl,Nat.le_trans (promise hr hx) ?_⟩
    apply Nat.pow_le_pow_left
    by_cases h : total m x≤t
    · have := small h; omega
    have := large (Nat.lt_of_not_le h); omega
  unfold query SizeGate.Gate
  rw [SizeGate.parse_code .binary _ _ (by omega : 2≤dim m r x)]
  exact e

/-- 奇数项严格多数等价于拒绝本次距离查询。 -/
theorem slider_majority (a : Nat) (hr : 1≤r) :
    let m := 2*a+1
    Projected m (4*top m r+3) (query m r a) ∧ ∀ x, Binary m x →
    GapGate slider r (query m r a x) ∧
    (¬SizeGate.Gate (SizeGate.threshold slider) .binary (query m r a x) ↔ m<2*total m x) := by
  obtain ⟨p,q⟩ := slider_projection (by omega : a<2*a+1) hr
  refine ⟨p,?_⟩
  intro x hx
  obtain ⟨g,h⟩ := q x hx
  refine ⟨g,?_⟩
  rw [h]
  omega

theorem slider_quadratic (ht : t<m) (hr : 1≤r) :
    ∃ L q, L≤sideCost r*m^2 ∧ Projected m L q ∧ ∀ x, Binary m x →
      GapGate slider r (q x) ∧
      (SizeGate.Gate (SizeGate.threshold slider) .binary (q x) ↔ total m x≤t) := by
  exact ⟨_,_,quadratic r (by omega : 0<m),slider_projection ht hr⟩

end SquareProjection
#print axioms SquareProjection.slider_projection
#print axioms SquareProjection.slider_majority
#print axioms SquareProjection.slider_quadratic

