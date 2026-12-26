-- SPDX-License-Identifier: MIT
-- 统一入口。交付对象只由原始粗格图构造，独立于被选的接入树和方向。
import Commission
import OptimalDirection
import GridHamming

namespace Upper.Forge
open TileCharge Grid Physical Network
variable {r : Kit} {n m : Nat} {i : Bool} {vs : List Nat} {β : Pos n}
variable {tags : Nat → Option Tag} {w : Wires m} {z y : SwitchCost.Bits m}

theorem manufactured (h : Spec r n) (names : Named r) (alternates : Alternating r) :
    ∃ a : Factory r, Spec a.kit n ∧ a.kit.Ready n ∧ Grid.Furnished a.kit := by
  obtain ⟨a⟩ := factory_available h
  exact ⟨a,a.spec h,a.ready h,a.furnished h names alternates⟩

theorem from_tags (h : Spec r n) (names : Named r) (settings : Marked r tags)
    (agree : Readable r tags) :
    ∃ a : Factory r, Spec a.kit n ∧ a.kit.Ready n ∧ Marked a.kit tags ∧ Grid.Furnished a.kit := by
  obtain ⟨a,draw,ready,upper⟩ := manufactured h names (Readable.alternating settings agree)
  exact ⟨a,draw,ready,⟨settings.code,settings.ends⟩,upper⟩

theorem drawn (h : Spec r n) (ready : r.Ready n) (upper : Grid.Furnished r) :
    Dual.Drawn r.plan n := by
  intro i vs tree
  obtain ⟨a,actual⟩ := upper i vs tree
  exact ⟨a,actual.static ready h tree⟩

def bits (w : Wires m) (vs : List Nat) : SwitchCost.Bits m := fun j => decide (w.right j ∈ vs)

theorem reads (agree : Readable r (w.tags z))
    (tree : Junction.Tree r.g (r.plan.remaining i) vs) :
    w.Reads vs (bits w vs) := by
  intro j
  have pair : w.left j ∈ vs ↔ w.right j ∉ vs :=
    agree _ _ (w.tags_pipe z j) i vs tree
  simp [bits,pair]

theorem readout (settings : Marked r (w.tags z)) (ready : r.Ready n)
    (agree : Readable r (w.tags z)) (tree : Junction.Tree r.g (r.plan.remaining i) vs) :
    r.plan.cost i vs = rawCost r i (SwitchCost.distance z (bits w vs)) :=
  settings.cost ready (reads agree tree) i

namespace Factory

variable (a : Factory r)
theorem marked (settings : Marked r tags) : Marked a.kit tags :=
  ⟨settings.code,settings.ends⟩

theorem readable (agree : Readable r tags) : Readable a.kit tags := agree

theorem real_cost (h : Spec r n) (names : Named r) (settings : Marked r (w.tags z))
    (agree : Readable r (w.tags z)) (home : emb β = corner0)
    (tree : Junction.Tree r.g (r.plan.remaining i) vs) :
    ∃ qs, Walk β (a.kit.raw.paint β) β qs id β ∧
      qs.length = rawCost a.kit i (SwitchCost.distance z (bits w vs)) ∧ BothEnds β qs i := by
  obtain ⟨qs,walk,cost,ends⟩ := a.solve h names (Readable.alternating settings agree) home tree
  have bill := readout (a.marked settings) (a.ready h) (a.readable agree) tree
  exact ⟨qs,walk,cost.trans bill,ends⟩

theorem optimal (h : Spec r n) (names : Named r) (settings : Marked r (w.tags z))
    (agree : Readable r (w.tags z)) (home : emb β = corner0) (size : m ≤ r.M)
    (someTree : ∃ i vs, Junction.Tree r.g (r.plan.remaining i) vs)
    {qs : List (Pos n)} (legal : Walk β (a.kit.raw.paint β) β qs id β) :
    ShortestClosed β (a.kit.raw.paint β) qs ↔
      ∃ i vs, Junction.Tree r.g (r.plan.remaining i) vs ∧ a.kit.plan.cost i vs = qs.length ∧
        BothEnds β qs i ∧ sideStep (!i) ∉ (β::qs).map emb ∧
        ∀ l ws, Junction.Tree r.g (r.plan.remaining l) ws →
          a.kit.plan.cost i vs ≤ a.kit.plan.cost l ws := by
  have bound := Nat.le_trans (Nat.le_of_eq ((a.marked settings).active (a.ready h))) size
  exact (a.ready h).optimal_iff (a.spec h) home
    (a.furnished h names (Readable.alternating settings agree)) bound someTree legal

#print axioms manufactured
#print axioms from_tags
#print axioms real_cost
#print axioms optimal
end Factory

-- MARKER
end Upper.Forge
