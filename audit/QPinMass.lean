-- SPDX-License-Identifier: MIT
-- 所有系数之和先于进制选取，保证每一块都不会从低位收到进位。
import QPins
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace WeightProjection
open SharedLine
variable {m r t c d : Nat} {ps : List Pin}

theorem mass_join (l t : List Pin) : mass (l++t)=mass l+mass t := scan_append _ _ _
theorem mass_head (p : Pin) (t : List Pin) : mass (p::t)=p.scale+mass t := rfl

theorem plus_mass (m r c d : Nat) : mass (plusPins m r c d)≤m*c := by
  rw [mass,plusPins,scan_rack]
  apply sum_le
  intro _ _;simp [scan,fixed]

theorem minus_mass (m r c d : Nat) : mass (minusPins m r c d)≤m*c := by
  rw [mass,minusPins,scan_rack]
  apply sum_le
  intro _ _;simp [scan,wire]

theorem pair_mass (m r : Nat) : mass (pairPins m r)≤m*(m*3) := by
  rw [mass,pairPins,scan_rack]
  apply sum_le
  intro _ _
  exact plus_mass _ _ _ _

theorem gap_mass (m r : Nat) : mass (gapPins m r)≤m*(m*6) := by
  rw [mass,gapPins,scan_rack]
  apply sum_le
  intro i _
  rw [scan_rack]
  apply sum_le
  intro j _
  split <;> simp [scan,wire]

theorem dim_room (m r : Nat) : mass (dimPins m r)<base m r := by
  have v := big_poly m r
  have h := plus_mass m r 1 0
  have k := minus_mass m r 1 0
  have nn := Nat.zero_le (m*m)
  have pp := Nat.zero_le (m*m*m)
  rw [dimPins,mass_head,dimTail,mass_join]
  simp only [fixed]
  omega

theorem k_room (m r : Nat) (ht : t<m) : mass (kPins m r t)<base m r := by
  have v := big_poly m r
  have h := plus_mass m r 3 (H m r+H m r)
  have k := minus_mass m r 3 (H m r+H m r)
  have pair := pair_mass m r
  have diff := gap_mass m r
  rw [←Nat.mul_assoc] at pair diff
  have pp := Nat.zero_le (m*m*m)
  rw [kPins,mass_head,kTail,mass_head,mass_join,mass_join,mass_join]
  simp only [fixed]
  omega

end WeightProjection
#print axioms WeightProjection.dim_room
#print axioms WeightProjection.k_room
