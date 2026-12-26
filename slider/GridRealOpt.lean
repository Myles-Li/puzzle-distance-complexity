-- SPDX-License-Identifier: MIT
import GridRealization

/-!
无论 δ 和 h 如何组合，从同一完整盘族读出最短费用与全部可选、必选首步。
若公式不可满足，棋盘仍可还原，但任何解都超过设计阈值。
-/
namespace Grid.Realization
open TileCharge Physical SwitchCost PuzzleLogic
variable {m r δ : Nat} {Y : Type} {R : Bits m → Y → Prop} {side : Y → Bool}
    {p : Panel m}

def Minimum (R : Bits m → Y → Prop) (side : Y → Bool) (K δ : Nat)
    (z q : Bits m) (y : Y) :=
  R q y ∧ ∀ u v, R u v → price K δ z q (side y)≤price K δ z u (side v)

theorem price_cap (K δ : Nat) (z q : Bits m) (i : Bool) :
    price K δ z q i ≤ K+2*(m+δ) := by
  have := ham_upper z q
  unfold price
  split <;> omega

namespace Ledger

theorem within (h : Ledger p δ R side) (z : Bits m) (L : Nat) (le : L≤p.base+2*(m+δ)) :
    Within p.rule (p.board z) L ↔ ∃ q y, R q y ∧ price p.base δ z q (side y)≤L := by
  constructor
  · rintro ⟨qs,path,sh⟩
    obtain ⟨q,y,yes,cost,_⟩ := h.read z qs path (Nat.le_trans sh le)
    exact ⟨q,y,yes,Nat.le_trans cost sh⟩
  rintro ⟨q,y,yes,cheap⟩
  obtain ⟨qs,path,len,_⟩ := h.write z q y yes
  exact ⟨qs,path,Nat.le_trans (Nat.le_of_eq len) cheap⟩

theorem realized (h : Ledger p δ R side) (z q : Bits m) (y : Y) (good : Minimum R side p.base δ z q y) :
    Exact p.rule (p.board z) (price p.base δ z q (side y)) := by
  have cap := price_cap p.base δ z q (side y)
  refine ⟨(h.within _ _ cap).mpr ⟨q,y,good.1,Nat.le_refl _⟩,?_⟩
  intro qs path
  by_cases cheap : qs.length ≤ p.base+2*(m+δ)
  · obtain ⟨u,v,yes,cost,_⟩ := h.read z qs path cheap
    exact Nat.le_trans (good.2 u v yes) cost
  exact Nat.le_trans cap (Nat.le_of_lt (Nat.lt_of_not_le cheap))

theorem unpack (h : Ledger p δ R side) (sat : Feasible R) (z : Bits m) (qs : List (Pos p.side))
    (best : Optimal p.rule (p.board z) qs) :
    ∃ q y, Minimum R side p.base δ z q y ∧ qs.length=price p.base δ z q (side y) ∧
      OnlySide p.blank qs (side y) := by
  obtain ⟨t,x,ok⟩ := sat
  have least (u : Bits m) (v : Y) (good : R u v) : qs.length≤price p.base δ z u (side v) := by
    obtain ⟨ts,path,len,_⟩ := h.write z u v good
    exact Nat.le_trans (best.2.2 _ path) (Nat.le_of_eq len)
  have cap := Nat.le_trans (least t x ok) (price_cap _ _ _ _ _)
  obtain ⟨q,y,yes,cheap,tight⟩ := h.read z qs best.1 cap
  have same := Nat.le_antisymm (least q y yes) cheap
  exact ⟨q,y,⟨yes,fun u v other => Nat.le_trans cheap (least u v other)⟩,same,tight same.symm⟩

#print axioms within
#print axioms realized
#print axioms unpack

theorem encode (h : Ledger p δ R side) {z q : Bits m} {y : Y}
    (best : Minimum R side p.base δ z q y) :
    ∃ qs, Optimal p.rule (p.board z) qs ∧ Starts qs (side y) := by
  obtain ⟨qs,path,len,first⟩ := h.write z q y best.1
  exact ⟨qs,((h.realized z q y best).optimal path).mpr len,first⟩

theorem via (h : Ledger p δ R side) (sat : Feasible R) (z : Bits m) (i : Bool) :
    Via p.blank (p.board z) i ↔ ∃ q y, Minimum R side p.base δ z q y ∧ side y=i := by
  constructor
  · rintro ⟨qs,opt,first⟩
    obtain ⟨q,y,best,_,both⟩ := h.unpack sat z qs opt
    exact ⟨q,y,best,both.starts.unique first⟩
  rintro ⟨q,y,best,rfl⟩
  exact h.encode best

theorem must (h : Ledger p δ R side) (sat : Feasible R) (z : Bits m) (i : Bool) :
    Must p.blank (p.board z) i ↔ ∀ q y, Minimum R side p.base δ z q y → side y=i := by
  constructor
  · intro all q y best
    obtain ⟨qs,opt,first⟩ := h.encode best
    exact first.unique (all.2 _ opt)
  intro force
  refine ⟨?_,?_⟩
  · obtain ⟨u,y,good⟩ := sat
    obtain ⟨qs,path,_⟩ := h.write z u y good
    exact ⟨qs,path⟩
  intro qs opt
  obtain ⟨q,y,best,_,both⟩ := h.unpack sat z qs opt
  rw [← force _ _ best]
  exact both.starts

theorem over (h : Ledger p δ R side) (z : Bits m) :
    ¬ Feasible R ↔ ¬ Within p.rule (p.board z) (p.base+2*(m+δ)) := by
  rw [h.within z _ (Nat.le_refl _)]
  constructor
  · rintro no ⟨q,y,good,_⟩
    exact no ⟨q,y,good⟩
  rintro no ⟨q,y,good⟩
  exact no ⟨q,y,good,price_cap _ _ _ _ _⟩

#print axioms encode
#print axioms via
#print axioms must
#print axioms over

end Ledger

end Grid.Realization
