-- SPDX-License-Identifier: MIT
import Coarse

/-!
粗单位边上的标记。方向先规范化为正 x 或正 y。删除指定边后，
沿同管其余单位边侧别不变。两侧交口的身份仅由粗格的端点表给定。
-/
namespace Coarse
open TileCharge

structure Divider where
  axis : Bool
  low : Cell
  side : Cell → Bool
  endId : Bool → Nat

def Divider.high (s : Divider) := if s.axis then southOf s.low else eastOf s.low

structure Divides (a : Drawing) (j : Nat) (s : Divider) : Prop where
  wire : a.At s.low s.high j
  left : s.side s.low = false
  right : s.side s.high = true
  same : ∀ p q, a.At p q j → s.side p = s.side q ∨
    (p = s.low ∧ q = s.high) ∨ (p = s.high ∧ q = s.low)
  endId : ∀ v, a.real v → ∀ q, a.At (a.fork v).pos q j →
    v = s.endId (s.side (a.fork v).pos)

#print axioms Divider.high
#print axioms Divides

end Coarse
