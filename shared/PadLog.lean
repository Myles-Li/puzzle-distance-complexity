-- SPDX-License-Identifier: MIT
-- 记录违背曼哈顿严格下降的全部牌号。每次上升记一次，允许同一张牌重复。
import PadOne
open ClearRows Parking OptimalSearch Belt.Reversed
namespace MDPad
inductive Log {n : Nat} (X : Normal n) : Nat → Normal n → List (Number n) → Prop
  | root : Log X 0 X []
  | good {k Y Z l i} (prev : Log X k Y l) (e : RealEdge n Y Z) (hit : Y.1 i=Z.2)
      (down : Geo.weight (rowGoal n) Z i+1=Geo.weight (rowGoal n) Y i) :
      Log X (k+1) Z l
  | bad {k Y Z l i} (prev : Log X k Y l) (e : RealEdge n Y Z) (hit : Y.1 i=Z.2)
      (up : Geo.weight (rowGoal n) Y i+1=Geo.weight (rowGoal n) Z i) :
      Log X (k+1) Z (i::l)
end MDPad
