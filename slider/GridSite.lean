-- SPDX-License-Identifier: MIT
import GridStatement
import TileReady

/-!
将整数布局直接送入标准角目标的有界位移棋盘族。
本层只需一个 AIG.Frame.Blueprint，内部使用同一份表号。
-/
namespace Grid
open TileCharge Physical SwitchCost PuzzleLogic TileNet.Frame
open DirectedTRVB AIG

namespace Braid
variable {m r : Nat} {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}

theorem site (b : AIG.Frame.Blueprint d is gs z) (pick : Fin m → I)
    (one : _root_.Marked.Injective pick) (l : AIG.Layers d) :
    ∃ p : Panel m, p.side = Site.width b m ∧ Local p ∧ p.Valid (AIGModel l pick) := by
  letI := b.q.eq
  exact materialize b.q.plan pick one l (Site.blue b).1 (Site.blue b).2.1 (Site.blue b).2.2

abbrev LayoutOf (f : Statement m (Fin r)) :=
  AIG.Frame.Blueprint (rawLogic f).net (rawEnum m r) (rawLogic f).gates none

theorem from_layout {f : Statement m (Fin r)} (b : LayoutOf f) :
    ∃ p : Panel m, p.side = Site.width b m ∧ Local p ∧ p.Valid (Holds f) := by
  obtain ⟨p,size,small,valid⟩ := site b (rawPin r) (raw_distinct r) (rawLogic f).schedule
  exact ⟨p,size,small,Embed.change valid (rawChange f)⟩

theorem protected_layout {f : Statement m (Fin r)} (b : LayoutOf (parityForm f)) :
    ∃ p : Panel m, p.side = Site.width b (TripleSize m) ∧ Local p ∧ p.Valid (Holds f) := by
  obtain ⟨p,size,⟨short,close⟩,valid⟩ := from_layout b
  refine ⟨p.closed,size,⟨?_,?_⟩,p.valid_closed f valid⟩
  · change p.base+2*m ≤ 2*(p.side*p.side)
    unfold TripleSize at short
    omega
  exact fun z => close (padded z)

#print axioms site
#print axioms from_layout
#print axioms protected_layout
end Braid
end Grid
