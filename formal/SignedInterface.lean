-- SPDX-License-Identifier: MIT
-- 对每位找出一行一列。其余行的所有偏移保持不变。
import SignedExact
import LoopThreeSupport
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool}


theorem widePrepared (h : G.Sound) (a : G.light) (zalt : ∀ i, G.dest i false≠G.dest i true) :
    ∃ ρ c, ThreeWay.Spec G.wideSide G.wideRows (indices G.size) ρ c G.widePaint := by
  obtain ⟨ρ,u⟩ := wideHold h
  have ge := wideColumns h a
  let c := fun i => Classical.choose (signed_select h i ge)
  refine ⟨ρ,c,by have := (wideSide_bound h).1; omega,
    G.wideDesign,fun w r => G.signed_period w G.wideSide (G.wideOwn r),wideValid h a zalt,
    u.member,u.unique,?_,?_,?_,?_⟩
  · intro i
    have q := (Classical.choose_spec (signed_select h i ge)).1
    exact ⟨q.1,Int.lt_of_lt_of_le q.2 ge⟩
  · intro r m off w v
    exact signed_stable (fun j eq => (h.apart (u.rest r m off) j eq).elim) _
  · intro i w v e
    unfold widePaint
    rw [u.read]
    apply signed_stable
    intro j eq
    have d := pin_inject (distinct_cat.mp h.diff).2.1 i j (h.all i) (h.all j) eq
    subst j; exact e
  intro i d lo hi
  unfold widePaint
  rw [u.read]
  exact (Classical.choose_spec (signed_select h i ge)).2.2.2 d lo hi


#print axioms widePrepared
end LoopLock.Family.Net

