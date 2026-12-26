-- SPDX-License-Identifier: MIT
-- 从明确的外部距离夹界，导出任意阈值投影与精确的整数承诺。
import QWindow
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace WeightProjection
open SharedLine CubeGap
variable {m r t n T : Nat} {x : Bits} {D : Nat → Nat}

def DistanceBounds (D : Nat → Nat) := ∀ n, 256≤n →
  n^3≤D n+5*n ∧ D n≤n^3+4161*n^2*SizeGate.width n

theorem error_small (r : Nat) (hx : Binary m x) :
    let n := dim m r x
    5*n≤U m r ∧ 4161*n^2*SizeGate.width n≤U m r := by
  obtain ⟨lo,hi,len⟩ := dim_window r hx
  let n := dim m r x
  let T := top m r
  have sq : n^2≤2^(2*(T+1)) := by
    rw [Nat.mul_comm 2,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt hi) _
  have upper : 4161*n^2*SizeGate.width n≤U m r := by
    have len' : SizeGate.width n=T+1 := len
    rw [len',Nat.mul_assoc,Nat.mul_left_comm 4161 (n^2)]
    have le := Nat.mul_le_mul sq (coeffTable (posTop m r))
    rw [←Nat.pow_add] at le
    rw [(top_shape m r).2]
    exact Nat.le_trans le (Nat.pow_le_pow_right (by decide) (largeGap m r))
  have low : 5*n≤4161*n^2*SizeGate.width n := by
    have pos : 0<n := Nat.lt_of_lt_of_le (by decide) lo
    have small : n≤n^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ pos
    exact Nat.le_trans (Nat.mul_le_mul (by decide) small)
      (Nat.le_mul_of_pos_right _ (SizeGate.width_pos _))
  exact ⟨Nat.le_trans low upper,upper⟩

theorem error_ok (r : Nat) (hx : Binary m x) (bounds : DistanceBounds D) :
    let n := dim m r x
    n^3≤D n + U m r ∧ D n≤n^3+U m r := by
  obtain ⟨lo,_⟩ := dim_window r hx
  obtain ⟨l,h⟩ := bounds _ lo
  obtain ⟨a,b⟩ := error_small r hx
  exact ⟨Nat.le_trans l (Nat.add_le_add_left a _),Nat.le_trans h (Nat.add_le_add_left b _)⟩

theorem promise (hr : 1≤r) (hx : Binary m x) :
    (dim m r x)^(3*r-1)≤(U m r)^r := by
  have hi := (dim_window r hx).2.1
  have power := Nat.pow_le_pow_left (Nat.le_of_lt hi) (3*r-1)
  rw [←Nat.pow_mul] at power
  rw [(top_shape m r).2,←Nat.pow_mul]
  exact Nat.le_trans power (Nat.pow_le_pow_right (by decide) (gapPromise m r hr))

theorem answer (r t : Nat) (hx : Binary m x) (bounds : DistanceBounds D) :
    let n := dim m r x
    let k := threshold m r t x
    (total m x≤t → D n+U m r≤k) ∧
    (t<total m x → k+U m r≤D n) ∧
    (D n≤k ↔ total m x≤t) := by
  obtain ⟨lo,hi⟩ := error_ok r hx bounds
  exact CubeGap.project _ _ _ _ _ _ t _ _ (split_products m r x)
    (pow_pos m r _) (tail_le r hx) lo hi

end WeightProjection
#print axioms WeightProjection.promise
#print axioms WeightProjection.answer
