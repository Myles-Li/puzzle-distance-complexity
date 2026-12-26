-- SPDX-License-Identifier: MIT
-- 逐位投影总定理。全语言与承诺集在同一个规范输入上判定，距离上下界为显式参数。
import QWireTape
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace WeightProjection
open SharedLine
variable {m r t : Nat} {D : Nat → Nat}

/-- 用非负整数幂表示距离间隙至少 n^(3-1/r)。 -/
def GapGate (D : Nat → Nat) (r : Nat) (q : SizeGate.Tape) :=
  ∃ n k, 256≤n ∧ q=SizeGate.encode .binary n k ∧
    n^(3*r-1)≤((D n-k)+(k-D n))^r

theorem length_formula (m r : Nat) :
    4*top m r+3=4*((4*m+4*r+128)*((4*r+24)*(8*((m*m+1)*(m+1)))))+3 := rfl

theorem exact_projection (bounds : DistanceBounds D) (ht : t<m) (hr : 1≤r) :
    Projected m (4*top m r+3) (query m r t) ∧ ∀ x, Binary m x →
    GapGate D r (query m r t x) ∧
    (SizeGate.Gate (SizeGate.threshold D) .binary (query m r t x) ↔ total m x≤t) := by
  refine ⟨wires r ht,?_⟩
  intro x hx
  obtain ⟨small,large,e⟩ := answer r t hx bounds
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
theorem strict_majority (a : Nat) (bounds : DistanceBounds D) (hr : 1≤r) :
    let m := 2*a+1
    Projected m (4*top m r+3) (query m r a) ∧ ∀ x, Binary m x →
    GapGate D r (query m r a x) ∧
    (¬SizeGate.Gate (SizeGate.threshold D) .binary (query m r a x) ↔ m<2*total m x) := by
  obtain ⟨p,q⟩ := exact_projection bounds (by omega : a<2*a+1) hr
  refine ⟨p,?_⟩
  intro x hx
  obtain ⟨g,h⟩ := q x hx
  refine ⟨g,?_⟩
  rw [h]
  omega

end WeightProjection
#print axioms WeightProjection.length_formula
#print axioms WeightProjection.exact_projection
#print axioms WeightProjection.strict_majority
