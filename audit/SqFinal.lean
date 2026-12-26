-- SPDX-License-Identifier: MIT
-- 固定间隙阶次时仅需二次长度。只用整数条件，总长度含分隔符。
import SqWeight
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace SquareProjection
open SharedLine
open WeightProjection (Bits Binary DistanceBounds GapGate Projected join_bits)
open SizeGate (encode)

def query (m r t : Nat) (x : Bits) := encode .binary (dim m r x) (threshold m r t x)
theorem wires {m t : Nat} (r : Nat) (ht : t<m) : Projected m (4*top m r+3) (query m r t) := by
  have h := dim_output m r
  have f := k_output r ht
  have v := join_bits h.1 (fun x hx => (h.2 x hx).2.2) f.1 (fun x hx => (f.2 x hx).2.2)
  have eq : pitch m r*H m r+1+(pitch m r*(3*H m r)+1)+1=4*top m r+3 := by
    rw [top,Nat.mul_left_comm (pitch m r) 3];omega
  rw [eq] at v
  exact v


variable {m r t : Nat} {D : Nat → Nat}

def sideCost (r : Nat) := 4*8*(8*r+24)*8*2*128*65*2+3

theorem quadratic (r : Nat) (h : 0<m) : 4*top m r+3 ≤ sideCost r*m^2 := by
  have small : Q m ≤ 128*(65*m) :=
    Nat.le_trans (prime m).2.2.1 (Nat.mul_le_mul_left _ (by omega))
  have cap : G m ≤ 2*(128*(65*m))*(2*m) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ small) (by omega)
  have one : 3≤3*m^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos h)
  rw [sideCost,Nat.add_mul]
  refine Nat.add_le_add ?_ one
  refine Nat.le_trans (Nat.mul_le_mul_left 4
    (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left (8*r+24) (Nat.mul_le_mul_left 8 cap)))) (Nat.le_of_eq ?_)
  simp only [Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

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

theorem bounded_projection (bounds : DistanceBounds D) (ht : t<m) (hr : 1≤r) :
    ∃ L q, L≤sideCost r*m^2 ∧ Projected m L q ∧ ∀ x, Binary m x →
      GapGate D r (q x) ∧
      (SizeGate.Gate (SizeGate.threshold D) .binary (q x) ↔ total m x≤t) := by
  exact ⟨_,_,quadratic r (by omega : 0<m),exact_projection bounds ht hr⟩

end SquareProjection
#print axioms SquareProjection.quadratic
#print axioms SquareProjection.exact_projection
#print axioms SquareProjection.strict_majority

#print axioms SquareProjection.bounded_projection

