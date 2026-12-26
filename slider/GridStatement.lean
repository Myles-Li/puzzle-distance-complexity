-- SPDX-License-Identifier: MIT
import GridRibbon
import GridBounds

/-!
从新式负文字选根布局直接构造任一布尔陈述的 Panel。
输出同时包含明确边长、所有阈值的统一上界和逐格位移。
-/
namespace Grid
open TileCharge Physical SwitchCost PuzzleLogic Upper.Forge
open TileNet TileNet.Frame DirectedTRVB AIG
variable {m s : Nat}

def Local (p : Panel m) :=
  p.base + 2*m ≤ 2*(p.side*p.side) ∧
  ∀ z v, MD (emb (p.board z v)) (emb v) ≤ 2

namespace Braid
variable {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {f : ArcNet.Network B}
    {φ : Vertex I G → B} {z : I} {a : Tiles.Map}

theorem materialize (p : AIG.Frame.Program d is gs z f φ)
    (pick : Fin m → I) (one : _root_.Marked.Injective pick) (l : AIG.Layers d)
    (layout : Layout (AIG.Frame.data p) (Diagram p) true a)
    (localOK : a.Verified (s:Int) P Q) (fib : a.Fibers P Q (rest (AIG.Frame.data p))) :
    ∃ panel : Panel m, panel.side = span (AIG.Frame.data p) m s ∧ Local panel ∧
      panel.Valid (AIGModel l pick) := by
  have source : TileNet.Ready (starter p pick one a) (span (AIG.Frame.data p) m s)
      ((marks p pick one).wires.tags (zeros m)) :=
    assemble p pick one (zeros m) (fun _ => []) layout localOK fib (Nat.zero_le _)
  obtain ⟨spec,names,slots,read⟩ := source
  obtain ⟨family⟩ := Family.build spec slots
  have home : emb (origin p m s) = corner0 := rfl
  exact ⟨family.panel home,rfl,
    ⟨family.simple_budget home (Nat.le_refl _),family.displacement home⟩,
    family.valid names read home rfl (Nat.le_refl _) (words p pick one l a)⟩

end Braid

namespace Braid
variable {B : Type} [DecidableEq B] {a : Tiles.Map} {r : Nat}
    {f : Statement m (Fin r)} {net : ArcNet.Network B}
    {φ : AIG.Vertex (PuzzleLogic.Raw m r) (rawLogic f).G → B}

theorem statement (p : AIG.Frame.Program (rawLogic f).net (rawEnum m r)
      (rawLogic f).gates none net φ)
    (layout : Layout (AIG.Frame.data p) (Diagram p) true a)
    (localOK : a.Verified (s:Int) P Q) (fib : a.Fibers P Q (rest (AIG.Frame.data p))) :
    ∃ panel : Panel m, panel.side = span (AIG.Frame.data p) m s ∧ Local panel ∧
      panel.Valid (Holds f) := by
  obtain ⟨panel,size,small,valid⟩ := materialize p (rawPin r) (raw_distinct r)
    (rawLogic f).schedule layout localOK fib
  exact ⟨panel,size,small,Embed.change valid (rawChange f)⟩

theorem statement_ranks (p : AIG.Frame.Program (rawLogic f).net (rawEnum m r)
      (rawLogic f).gates none net φ)
    (layout : Layout (AIG.Frame.data p) (Diagram p) true a)
    (localOK : a.Verified (s:Int) P Q) (ranks : a.Ranks P Q (rest (AIG.Frame.data p))) :
    ∃ panel : Panel m, panel.side = span (AIG.Frame.data p) m s ∧ Local panel ∧
      panel.Valid (Holds f) :=
  statement p layout localOK (localOK.fibers_of_ranks ranks)

#print axioms materialize
#print axioms statement
#print axioms statement_ranks
end Braid

end Grid
