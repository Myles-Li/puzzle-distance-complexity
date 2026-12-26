-- SPDX-License-Identifier: MIT

-- 两套非负权重间的路径比较。不停机质量和已停机质量在同一比例下增长。
import RiseFlow
import TempReal
open OptimalSearch
namespace Geo.Basin.Temp.Rise
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {α : Type} {V U : List α} {x y : α} {T T' : Schedule α}
variable {G : Boundary α} {c i B B' : Nat}

def Covers (T T' : Schedule α) (c : Nat) :=
  ∀ i x y, c*T i x y≤T' i x y

theorem lift_safe (h : Covers T T' c) (V : List α) (G : Boundary α)
    (i : Nat) (x y : α) : c^i * live V T G i x y ≤ live V T' G i x y := by
  induction i generalizing y with
  | zero => simp [live]
  | succ i ih =>
    rw [live,live,mul_sum,Nat.pow_succ]
    apply sum_le
    intro z _
    rw [safe,safe]
    split
    · simp
    rw [Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (ih z) (h _ z y)

theorem lift_paid (h : Covers T T' c) (V : List α) (G : Boundary α)
    (i : Nat) (x : α) : c^i * paid V T G i x≤paid V T' G i x := by
  rw [paid,paid,mul_sum]
  apply sum_le
  intro y _
  split
  · exact lift_safe h V G i x y
  simp

theorem lift_escape (h : Covers T T' c) (V : List α) (G : Boundary α)
    (i : Nat) (x : α) : c^i * escape V T G i x≤escape V T' G i x := by
  rw [escape,escape,mul_sum]
  apply sum_le
  intro y _
  rw [safe,safe]
  split
  · simp
  exact lift_safe h V G i x y

theorem lift_spend (h : Covers T T' c) (big : c*B≤B') (V : List α)
    (G : Boundary α) (i : Nat) (x : α) :
    c^i * spend V T G B i x≤spend V T' G B' i x := by
  induction i with
  | zero => exact lift_paid h V G 0 x
  | succ i ih =>
    rw [spend,spend,Nat.mul_add]
    apply Nat.add_le_add _ (lift_paid h V G (i+1) x)
    rw [Nat.pow_succ,Nat.mul_comm (c^i),Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul big ih

#print axioms lift_spend

end
end Geo.Basin.Temp.Rise

