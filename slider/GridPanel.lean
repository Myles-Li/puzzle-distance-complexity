-- SPDX-License-Identifier: MIT
import GridWords

/-!
只要树的可见位序和给定关系有相同投影，就得到标准右下角目标的 Panel。
这里也保留根的取值，后续可以询问首步方向。
-/
namespace Grid
open TileCharge Physical SwitchCost PuzzleLogic Upper.Forge
variable {m n : Nat} {k : Kit} {w : Wires m} {z : Bits m} {β : Pos n}
  {Y : Type} {R : Bits m → Y → Prop} {side : Y → Bool}

def Describes (w : Wires m) (k : Kit) (R : Bits m → Y → Prop) (side : Y → Bool) :=
  ∀ i y, Word w k i y ↔ ∃ x, R y x ∧ side x = i

theorem other_seed (legible : Readable k (w.tags z)) (y : Bits m) :
    Readable k (w.tags y) := by
  intro j t eq
  obtain ⟨i,rfl,rfl⟩ := (w.tags_iff _ _ _).mp eq
  exact legible _ (w.select z i) (w.tags_pipe z i)

namespace Family
variable (a : Family w k n)

def panel (home : emb β = corner0) : Panel m :=
  ⟨n,turn β,turn_corner β home,a.K,fun z => transform (a.input β z),(a.gates home).rotate⟩

theorem embed (names : Named k) (read : Readable k (w.tags z))
    (home : emb β = corner0) (bias : k.bias = 0) (width : m ≤ k.M)
    (words : Describes w k R side) :
    Embed (physical β) R a.K (a.input β) := by
  have legible := other_seed read a.seed
  constructor
  · intro z q x good
    have accept := (words (side x) q).mpr ⟨x,good,rfl⟩
    obtain ⟨qs,ok,len,_⟩ := a.make_word names legible home bias z accept
    exact ⟨qs,ok,len⟩
  intro z qs ok lim
  obtain ⟨i,y,sel,lo,_⟩ := a.read_word legible home bias width z ok lim
  obtain ⟨x,yes,_⟩ := (words i y).mp sel
  exact ⟨y,x,yes,lo⟩

theorem valid (names : Named k) (read : Readable k (w.tags z))
    (home : emb β = corner0) (bias : k.bias = 0) (width : m ≤ k.M)
    (words : Describes w k R side) :
    (a.panel home).Valid R := (a.embed names read home bias width words).rotate

#print axioms panel
#print axioms embed
#print axioms valid
end Family
end Grid
