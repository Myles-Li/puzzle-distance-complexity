-- SPDX-License-Identifier: MIT
-- 无子盘的阶梯环。它的合法解严格递减，每个旧盘内部位置都不受外环影响。
import StairRoute
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled)
namespace MDStair
variable {k N r : Nat} {n : Fin k → Nat}
structure Ring.Bare (R : Ring n N r) (A : Normal N) : Prop where
  full : Filled N A
  blank : A.2=corner N
  short : ∀ i, Geo.weight (rowGoal N) A i≤2
  length : Geo.score N A=R.cells.length+1
  track : Track A (R.cells++[corner N]) (rowGoal N)
  origin : ∀ i, (R.win i).Fresh A
  clear : ∀ i, (R.win i).Guard A
end MDStair
