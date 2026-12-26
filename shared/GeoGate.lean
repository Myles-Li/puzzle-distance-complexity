-- SPDX-License-Identifier: MIT
import GeoClosed
/-!
底部通路可以任选一个标记位置付出多余两步。
总费用只数轨迹长度，分段点还要另证该数字确实曾经离开原位。
-/
open ClearRows
namespace Geo
open Nest
structure Gate (n q k : Nat) where
  region : XY → Prop
  fence : Boundary region
  valid : ∀ v, region v → InBoard n v ∧ v≠((n:Int),(n:Int)) ∧ edge q<v.1
  send : XY → XY
  sealed : ∀ v, region v → region (send v)
  altered : ∃ v, region v ∧ send v≠v
  port : Fin k → XY
  legal : ∀ i, region (port i)
  unique : ∀ i j, port i=port j → i=j
  fixed : ∀ i, send (port i)=port i
  motion : ∀ i : Fin k, ∃ (via : XY) (b c : Flow),
    Sound n (n,n) via b ∧ Sound n via (edge q,1) c ∧
    (b (port i)).pos≠port i ∧
    ∀ v, (compose b c v).pos=send v ∧
      (compose b c v).cost=md v (send v)+(if v=port i then 2 else 0) ∧
      (send v=v ∨ (edge q≤v.1 ∧ edge q<(send v).1))
end Geo
