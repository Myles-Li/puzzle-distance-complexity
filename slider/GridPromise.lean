-- SPDX-License-Identifier: MIT
import GridTotal

/-!
去掉可行性前提的整族棋盘归约。所有 2^m 个逐格补全均可达；
阈值投影按棋盘数计数，每个输入只贡献一张盘，不重复数证明。
-/
namespace Grid
open Physical TileCharge PuzzleLogic SwitchCost
variable {m r : Nat} {p : Panel m} {Y : Type} {R : Bits m → Y → Prop}

def boards (p : Panel m) := Filled (p.board (zeros m)) (p.board (ones m))

namespace Complete

theorem accepts (h : Complete p) (valid : p.Valid R) (z : Bits m) :
    Within p.rule (p.board z) p.base ↔ ∃ x, R z x := by
  have at_zero := h.threshold valid z 0 (Nat.zero_le m)
  rw [Nat.mul_zero,Nat.add_zero] at at_zero
  rw [at_zero]
  constructor
  · rintro ⟨q,x,hx,d⟩
    have eq := ham_zero.mp (Nat.eq_zero_of_le_zero d)
    exact ⟨x,eq.symm ▸ hx⟩
  rintro ⟨x,hx⟩
  exact ⟨z,x,hx,Nat.le_of_eq (ham_zero.mpr rfl)⟩

theorem worst (h : Complete p) (valid : p.Valid R) :
    WorstLE p.rule (boards p) p.base ↔ ∀ z, ∃ x, R z x := by
  constructor
  · intro all z
    have reach : Reach p.rule (p.board z) := by
      obtain ⟨qs,ok,_⟩ := h.all z
      exact ⟨qs,p.blank,ok⟩
    exact (h.accepts valid z).mp (all _ (h.cube.ok z) reach)
  intro all A ok _
  obtain ⟨z,rfl⟩ := h.cube.onto A ok
  exact (h.accepts valid z).mpr (all z)

theorem count (h : Complete p) (valid : p.Valid R) (k : Nat) :
    Number (fun A => boards p A ∧ Within p.rule A p.base) k ↔
      Number (fun z => ∃ x, R z x) k :=
  h.cube.parsimonious (h.accepts valid) k

#print axioms accepts
#print axioms worst
#print axioms count
end Complete

namespace Braid
open TileNet TileNet.Frame DirectedTRVB AIG
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}

theorem complete (b : AIG.Frame.Blueprint d is gs z) (pick : Fin m → I)
    (one : _root_.Marked.Injective pick) (l : AIG.Layers d) :
    ∃ p : Panel m, p.side = Site.width b m ∧ Complete p ∧ p.Valid (AIGModel l pick) := by
  letI := b.q.eq
  have source := Site.ready b pick one (zeros m) (fun _ => []) (Nat.zero_le 1)
  obtain ⟨spec,names,slots,read⟩ := source
  obtain ⟨family⟩ := Family.build spec slots
  have home : emb (origin b.q.plan m (Site.wide d is gs z)) = corner0 := rfl
  exact ⟨family.panel home,rfl,family.complete home (Nat.le_refl _),
    family.valid names read home rfl (Nat.le_refl _) (words b.q.plan pick one l _)⟩

theorem realized {f : Statement m (Fin r)} (b : LayoutOf f) :
    ∃ p : Panel m, p.side = Site.width b m ∧ Complete p ∧ p.Valid (Holds f) := by
  obtain ⟨p,size,ok,valid⟩ := complete b (rawPin r) (raw_distinct r) (rawLogic f).schedule
  exact ⟨p,size,ok,Embed.change valid (rawChange f)⟩

#print axioms complete
#print axioms realized
end Braid


theorem Braid.reduction {f : Statement m (Fin r)} (b : Braid.LayoutOf f) :
    ∃ p : Panel m, p.side = TileNet.Frame.Site.width b m ∧ Local p ∧
      Number (boards p) (2^m) ∧
      Number (fun v => p.board (zeros m) v ≠ p.board (ones m) v) (3*m) ∧
      (∀ A, boards p A → A p.blank = p.blank ∧ Within p.rule A (rescue p.side) ∧
        ∀ v, MD (emb (A v)) (emb v) ≤ 2) ∧
      (∀ z j, j ≤ m → (Within p.rule (p.board z) (p.base+2*j) ↔
        ∃ q x, Holds f q x ∧ distance z q ≤ j)) ∧
      (WorstLE p.rule (boards p) p.base ↔ ∀ z, ∃ x, Holds f z x) ∧
      (∀ t, Number (fun A => boards p A ∧ Within p.rule A p.base) t ↔
        Number (fun z => ∃ x, Holds f z x) t) := by
  obtain ⟨p,size,h,valid⟩ := Braid.realized b
  exact ⟨p,size,h.small,h.cube.countAll,h.endpoints.1,h.endpoints.2,h.threshold valid,
    h.worst valid,h.count valid⟩

#print axioms Braid.reduction

end Grid
