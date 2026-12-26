-- SPDX-License-Identifier: MIT
-- 合并两种行块与相邻列。坐标可从所属点与固定列序中读出。
import UncertainBits
import LoopChoiceData
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool}

theorem prepared (h : G.Sound) (a : G.light) :
    ∃ ρ c, Choice.Spec G.side G.rows (indices G.size) ρ c G.paint := by
  obtain ⟨ρ,u⟩ := hold h
  let c := fun i => Classical.choose (select_column h a i)
  refine ⟨ρ,c,(side_bound h).1,G.design,fun _ _ => vec_period _ _ _,valid h a,
    u.member,u.unique,fun i => (Classical.choose_spec (select_column h a i)).1,?_,?_,?_⟩
  · intro r m off w v
    exact stable (fun j eq => (h.apart (u.rest r m off) j eq).elim) _
  · intro i w v e
    unfold paint
    rw [u.read]
    apply stable
    intro j eq
    have d := pin_inject (distinct_cat.mp h.diff).2.1 i j (h.all i) (h.all j) eq
    subst j; exact e
  intro i d lo hi
  unfold paint
  rw [u.read]
  exact (Classical.choose_spec (select_column h a i)).2 d lo hi

#print axioms prepared
end LoopLock.Family.Net

