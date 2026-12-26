-- SPDX-License-Identifier: MIT
import GridPromise
import TileScale

/-!
把统一方盘的显式边长界写成只含自由输入位数、证明位数和公式大小的多项式。
该界约束题面和阈值，不把几何工厂的选择时间计入尺寸。
-/
namespace Grid
open Physical TileCharge PuzzleLogic SwitchCost TileNet.Frame
variable {m r : Nat} {f : Statement m (Fin r)}

def boundFromPorts (m t : Nat) :=
  let L := 500 + 100*t + 200*(t*t)
  4000000*((m+1)*(4*(L*L)+2)*(2*L+1))

def extent (m r size : Nat) := boundFromPorts m (21+3*(m+r+1)+156*size)

theorem bound_mono (m : Nat) {x y : Nat} (le : x ≤ y) :
    boundFromPorts m x ≤ boundFromPorts m y := by
  let size := fun t => 500 + 100*t + 200*(t*t)
  have len : size x ≤ size y := Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul le le))
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul len len)) _))
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) _))

theorem Braid.width_bound (b : Braid.LayoutOf f) :
    Site.width b m ≤ extent m r f.size := by
  apply Nat.le_trans (Site.span_cap b m)
  apply bound_mono m (x:=AIG.ports (rawEnum m r) (rawLogic f).gates)
  rw [AIG.ports,raw_size]
  have := (raw_cost f).1
  omega

theorem Braid.bounded (b : Braid.LayoutOf f) :
    ∃ p : Panel m, p.side ≤ extent m r f.size ∧ Complete p ∧ p.Valid (Holds f) := by
  obtain ⟨p,len,total,yes⟩ := Braid.realized b
  exact ⟨p,by rw [len]; exact Braid.width_bound b,total,yes⟩

#print axioms Braid.width_bound
#print axioms Braid.bounded
end Grid
