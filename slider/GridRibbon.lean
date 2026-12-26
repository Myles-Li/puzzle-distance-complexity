-- SPDX-License-Identifier: MIT
import GridPanel
import TileFrame

/-!
新版负文字根接线。用一套布线同时控制所有可见位串，允许观察根本身。
-/
namespace Grid.Braid
open TileCharge Physical SwitchCost PuzzleLogic Upper.Forge TileNet
open TileNet.Frame DirectedTRVB AIG
variable {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {f : ArcNet.Network B}
    {φ : Vertex I G → B} {z : I} {a : Tiles.Map} {s m : Nat}

variable (p : AIG.Frame.Program d is gs z f φ)
  (pick : Fin m → I) (one : _root_.Marked.Injective pick)

def starter (a : Tiles.Map) := input p pick one 0 (zeros m) a (fun _ => [])

theorem words (l : Layers d) (a : Tiles.Map) :
    Describes (marks p pick one).wires (starter p pick one a)
      (AIGModel l pick) (fun x => x z) := by
  intro i y
  constructor
  · rintro ⟨vs,tree,bits⟩
    obtain ⟨good,first,tags,_⟩ := AIG.Frame.backward l p (i:=i) tree
    have eq := read_unique (read_input p pick one tags) bits
    exact ⟨_,⟨good,fun j => congrFun eq j⟩,first⟩
  rintro ⟨x,⟨sat,hits⟩,rfl⟩
  obtain ⟨⟨tree,_⟩,_,lab⟩ := AIG.Frame.forward l p sat
  have eq : (fun j => x (pick j)) = y := funext hits
  exact ⟨AIG.Frame.build l p x,tree,eq ▸ read_input p pick one lab⟩

def origin (p : AIG.Frame.Program d is gs z f φ) (m s : Nat) :
    Pos (span (AIG.Frame.data p) m s) :=
  (⟨0,Nat.zero_lt_succ _⟩,⟨0,Nat.zero_lt_succ _⟩)

#print axioms words

theorem panel (l : AIG.Layers d)
    (layout : Layout (AIG.Frame.data p) (Diagram p) true a)
    (localOK : a.Verified (s:Int) P Q) (fib : a.Fibers P Q (rest (AIG.Frame.data p))) :
    ∃ panel : Panel m, panel.side = span (AIG.Frame.data p) m s ∧
      panel.Valid (AIGModel l pick) := by
  have source : TileNet.Ready (starter p pick one a) (span (AIG.Frame.data p) m s)
      ((marks p pick one).wires.tags (zeros m)) :=
    assemble p pick one (zeros m) (fun _ => []) layout localOK fib (Nat.zero_le _)
  obtain ⟨spec,names,slots,read⟩ := source
  obtain ⟨family⟩ := Family.build spec slots
  have home : emb (origin p m s) = corner0 := rfl
  exact ⟨family.panel home,rfl,
    family.valid names read home rfl (Nat.le_refl _) (words p pick one l a)⟩

theorem ranks (l : AIG.Layers d)
    (layout : Layout (AIG.Frame.data p) (Diagram p) true a)
    (localOK : a.Verified (s:Int) P Q) (ranks : a.Ranks P Q (rest (AIG.Frame.data p))) :
    ∃ panel : Panel m, panel.side = span (AIG.Frame.data p) m s ∧
      panel.Valid (AIGModel l pick) :=
  panel p pick one l layout localOK (localOK.fibers_of_ranks ranks)

#print axioms panel
#print axioms ranks

end Grid.Braid
