-- SPDX-License-Identifier: MIT
-- 均值增加尺度 n^(2+b/a) 时，异常比例的指数可达 n^(2b/a)。列出两个实际参数。
import AvgAmplify
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n M y a b D : Nat} {B : Nat → Board}

def paid (n D y e : Nat) := 2*D+1+66000*n*y^e

theorem spare_le (n x : Nat) (p : 0<x) : spare n (3*x)≤66000*n*x := by
  have e : n≤n*x := Nat.le_mul_of_pos_right _ p
  simp only [spare,Finishing.rate,Nat.mul_assoc,Nat.mul_add,Nat.add_mul]
  rw [Nat.mul_left_comm n 2,Nat.mul_left_comm n 3,Nat.mul_comm n 5]
  omega

theorem power_tail (hn : 5≤n) (r : Roster (Regular n) M B)
    (avg : weighted n M B (opt n)≤weighted n M B (rawMD n)+readers n M B*D)
    (pos : 0<y) (bound : n≤y^a) (sub : b≤a) :
    2^(y^(2*b))*weighted n M B (fun A =>
      if rawMD n A+paid n D y (a+b)<opt n A then 1 else 0) ≤ 8*readers n M B := by
  have room : n*n≤y^(2*b)*(y^(a-b))^2 := by
    rw [←Nat.pow_mul,←Nat.pow_add,show 2*b+(a-b)*2=a+a by omega,Nat.pow_add]
    exact Nat.mul_le_mul bound bound
  have shape : y^(a-b)*(2*y^(2*b)+y^(2*b))=3*y^(a+b) := by
    rw [show 2*y^(2*b)+y^(2*b)=3*y^(2*b) by omega,Nat.mul_left_comm,
      ←Nat.pow_add,show a-b+2*b=a+b by omega]
  have base := average_tail hn r avg (Nat.pow_pos pos) room (y^(2*b))
  rw [shape] at base
  refine Nat.le_trans (Nat.mul_le_mul_left _ (weighted_limit ?_)) base
  intro A _
  have u := spare_le n (y^(a+b)) (Nat.pow_pos pos)
  unfold paid
  split <;> split <;> omega

theorem twelve_fifths (hn : 5≤n) (r : Roster (Regular n) M B)
    (avg : weighted n M B (opt n)≤weighted n M B (rawMD n)+readers n M B*D)
    (pos : 0<y) (bound : n≤y^20) :
    2^(y^16)*weighted n M B (fun A =>
      if rawMD n A+paid n D y 28<opt n A then 1 else 0) ≤ 8*readers n M B :=
  power_tail (b:=8) hn r avg pos bound (by decide)

end BoardSpread
#print axioms BoardSpread.power_tail
#print axioms BoardSpread.twelve_fifths
