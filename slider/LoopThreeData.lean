-- SPDX-License-Identifier: MIT
import UncertainSigned
import LoopChoices

/-!
单列可变的带符号行环。直接沿用五点版的实盘表、按格查询与逆映射。
每个可变带内两值必在一个指定列上不同，不限制哪个值为正。
-/
namespace LoopLock.ThreeWay
variable {I : Type}

export Choice (off on lane Both Agrees Table Full ExactTables Identifies
  readBit tableRead tableOf tableOf_ok Covered)

structure Spec (n : Int) (rows cols : List Int) (ρ c : I → Int)
    (x : (I → Bool) → Int → Int → Int) : Prop where
  large : 3 ≤ n
  layout : ∀ w, Signed n 2 rows cols (x w)
  cycle : ∀ w r, periodic n (x w r)
  perm : ∀ w, BoardPerm n (puzzle n rows (x w))
  owned : ∀ i, ρ i ∈ rows
  unique : ∀ i j, ρ i=ρ j → i=j
  places : ∀ i, 0 ≤ c i ∧ c i<n
  fixed : ∀ r, r ∈ rows → (∀ i, ρ i≠r) → ∀ w v, x w r=x v r
  localBit : ∀ i w v, w i=v i → x w (ρ i)=x v (ρ i)
  differs : ∀ i d, 0≤d → d<n →
    (x (off I) (ρ i) d≠x (on I) (ρ i) d ↔ d=c i)

end LoopLock.ThreeWay
