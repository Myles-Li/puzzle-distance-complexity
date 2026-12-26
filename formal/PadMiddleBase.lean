-- SPDX-License-Identifier: MIT
-- 旧方盘右侧加框。去掉必经的前后两段，对余下路径逐牌记账。
import PadExact
open ClearRows Parking OptimalSearch Belt.Reversed
open OptimalSearch.Sliding.Hard (Filled advance)
namespace MDPad
set_option maxHeartbeats 1200000
variable {n t k j s u : Nat} {X : Normal n} {l : List (Number n)}
  {U V A B : Normal (n+t)}

structure Here (X : Normal n) (t k : Nat) (l : List (Number n))
    (A : Normal (n+t)) : Prop where
  old : ∀ i, Geo.md (cell n i) ((crop n t A).1 i)≤k+2
  rect : ∀ i, i∉l → Geo.md (X.1 i) ((crop n t A).1 i)+
    Geo.md ((crop n t A).1 i) (cell n i)=Geo.md (X.1 i) (cell n i)
  alien : ∀ j, ¬Regular n t j →
    ∃ z, ¬Slot n z ∧ Geo.md (down t (A.1 j)) z≤2*k

structure Safe (X : Normal n) (t k : Nat) (l : List (Number n))
    (A B : Normal (n+t)) : Prop where
  edge : RealEdge (n+t) A B
  src : Here X t k l A
  dst : Here X t k l B
  hit : ∀ i, A.1 (lift t i)=B.2 → i∉l →
    Geo.weight (rowGoal n) (crop n t B) i+1=Geo.weight (rowGoal n) (crop n t A) i

structure Middle (X : Normal n) (t k : Nat) (U V : Normal (n+t))
    (l : List (Number n)) : Prop where
  first : Copy X U
  last : Copy (rowGoal n) V
  cheap : l.length≤k
  path : ∃ r, Walk (Safe X t k l) U r V

end MDPad

