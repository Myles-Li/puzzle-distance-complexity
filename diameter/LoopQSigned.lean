-- SPDX-License-Identifier: MIT
-- 正负列保留原始点序费用，不额外要求访问全部顶点。
import LoopQSMass
import LoopQSTrip
import LoopQSSelect
import UncertainCost
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool} {n : Int}
variable {pi : List Int}

theorem signed_walk_cost (h : G.Sound) (apart : ∀ i, G.dest i false≠G.dest i true)
    (x : I → Bool) (ge : (G.size : Int)≤n)
    (d : distinct pi) (s : ∀ i, i∈pi → i∈G.vs) :
    travel n (G.signedVec x n) zeroVec pi =
      2*isum G.earn pi+2*(pieces (G.edges x) pi : Int) := by
  rw [signed_travel h apart x ge]
  exact walk_cost h x ge d s

theorem signed_full_cost (h : G.Sound) (apart : ∀ i, G.dest i false≠G.dest i true)
    (x : I → Bool) (ge : (G.size : Int)≤n) (ord : Order G.vs pi) :
    travel n (G.signedVec x n) zeroVec pi =
      2*G.absolute+2*(pieces (G.edges x) pi : Int) := by
  rw [signed_travel h apart x ge]
  exact full_cost h x ge ord

end LoopLock.Family.Net
#print axioms LoopLock.Family.Net.signed_walk_cost
#print axioms LoopLock.Family.Net.signed_full_cost

