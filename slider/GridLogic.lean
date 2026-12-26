-- SPDX-License-Identifier: MIT
import GridPaint

/-!
逻辑层需要的交口二选一并不另设假设。对任意接线程序，
只需管表、交口编号和尺寸一致，即可由图层反向读取定理推出。
-/
namespace Grid
open TileCharge Physical SwitchCost PuzzleLogic Upper.Forge
variable {m n : Nat} {k : Kit} {w : Wires m} {z : Bits m} {β : Pos n}
variable {I G T : Type} [DecidableEq I] [DecidableEq G] [DecidableEq T]
         {net : AIG.Circuit I G} {is : DirectedTRVB.Enum I} {gs : DirectedTRVB.Enum G}
         {wire : ArcNet.Network T} {φ : AIG.Vertex I G → T}

structure Matched (p : AIG.Program net is gs wire φ) (root : I) (mark : Fin m → I)
    (w : Wires m) (k : Kit) : Prop where
  index : Physical.Logic.Index k.plan p root
  names : Named k
  left : ∀ i, w.left i = pinName p root mark i false
  right : ∀ i, w.right i = pinName p root mark i true

variable {p : AIG.Program net is gs wire φ} {root : I} {mark : Fin m → I}

namespace Matched
variable (h : Matched p root mark w k)

theorem readable (h : Matched p root mark w k) (l : AIG.Layers net) (z : Bits m) :
    Readable k (w.tags z) := by
  intro j t tag b vs tree
  obtain ⟨i,rfl,rfl⟩ := (w.tags_iff _ _ _).mp tag
  have sel := (AIG.recover l p root (h.index.tree.mp tree)).2.2.1
  change w.left i ∈ vs ↔ w.right i ∉ vs
  rw [h.left,h.right,pinName,pinName,sel,sel]
  cases AIG.decodeTree p root vs (mark i) <;> decide

theorem alternating (h : Matched p root mark w k) (l : AIG.Layers net)
    (a : Family w k n) : Alternating k :=
  Readable.alternating a.slots (h.readable l a.seed)

end Matched

namespace Family
variable (a : Family w k n)

theorem index (idx : Physical.Logic.Index k.plan p root) (z : Bits m) :
    Physical.Logic.Index (a.root z) p root :=
  ⟨idx.trunk,idx.caps,idx.other,idx.legs,idx.hubs⟩

def K := 6 * (4 + a.plain.length + m) + 2*(k.plan.fixed + k.plan.depth + 1900*k.plan.scale)

theorem cost (z : Bits m) : startCost (a.root z) = a.K := by
  unfold K startCost RootPlan.base
  rw [a.paint.equalSize]
  have width : (a.root z).M = k.plan.M := rfl
  have hubs : (a.root z).t = k.plan.t := rfl
  have shared : a.paint.plain = a.plain := rfl
  simp only [RootPlan.fixed,RootPlan.depth,RootPlan.scale,RootPlan.rate,
    RootPlan.D,width,hubs,shared]

end Family

namespace Matched

theorem housing (h : Matched p root mark w k) (l : AIG.Layers net) (a : Family w k n)
    (z : Bits m) (x : I → Bool) (sat : AIG.eval l x = true) :
    ∃ d : Upper.Network.Dual, d.Static (a.root z) (x root)
      (AIG.witness l p root (a.root z).g.weight x) n := by
  obtain ⟨tree,_,_⟩ := h.index.to_tree l sat
  exact ⟨_,a.static_route h.names (h.alternating l a) z tree⟩

theorem sheets (h : Matched p root mark w k) (l : AIG.Layers net) (a : Family w k n)
    (home : emb β = corner0) (bias : k.bias = 0) (width : m ≤ k.M) :
    Sheets l p root mark β (a.input β) a.root a.K where
  index := a.index h.index
  fixed := a.static home
  cover := a.cover
  bias _ := bias
  room _ := width
  cost := a.cost
  layout := a.listed _ h.left h.right
  sites := h.housing l a

#print axioms readable
#print axioms Family.cost
#print axioms housing
#print axioms sheets
end Matched

end Grid
