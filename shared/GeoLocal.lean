-- SPDX-License-Identifier: MIT
import GeoGate
/-!
区域可以不是凸集。只需每块边界牌在首次离开时远离自己的终点。
总费用只数轨迹长度，分段点还要另证该数字确实曾经离开原位。
-/
open ClearRows
namespace Geo
open Nest
structure LocalGate (n q k : Nat) where
  region : XY → Prop
  valid : ∀ v, region v → InBoard n v ∧ v≠((n:Int),(n:Int)) ∧ edge q<v.1
  send : XY → XY
  fence : ∀ u v, ¬region u → region v → Adj u v → md (send v) u=md (send v) v+1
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

def Gate.localize {n q k : Nat} (g : Gate n q k) : LocalGate n q k :=
  ⟨g.region,g.valid,g.send,
    fun u v off on step => g.fence u v _ off on (g.sealed v on) step,
    g.sealed,g.altered,g.port,g.legal,g.unique,g.fixed,g.motion⟩
end Geo
