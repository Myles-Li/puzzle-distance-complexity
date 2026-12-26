-- SPDX-License-Identifier: MIT
import GridDirection

/-!
所有补全都已知相同最短距离时，判定是否有统一可选的第一步。
-/
namespace Grid
open Physical PuzzleLogic SwitchCost
variable {m r : Nat} {Y : Type} {R : Bits m → Y → Prop}
  {side : Y → Bool} {p : Panel m}

namespace Oriented

theorem via_zero (h : Oriented p R side) (z : Bits m) (here : ∃ y, R z y) (i : Bool) :
    Via p.blank (p.board z) i ↔ ∃ y, R z y ∧ side y = i := by
  obtain ⟨x,ok⟩ := here
  rw [h.via ⟨z,x,ok⟩]
  constructor
  · rintro ⟨q,y,⟨yes,minimal⟩,eq⟩
    have small := minimal _ _ ok
    rw [ham_refl] at small
    have same := ham_zero.mp (Nat.eq_zero_of_le_zero small)
    exact ⟨y,same.symm ▸ yes,eq⟩
  rintro ⟨y,yes,eq⟩
  exact ⟨z,y,⟨yes,fun _ _ _ => by rw [ham_refl]; exact Nat.zero_le _⟩,eq⟩

theorem equal_length (h : Oriented p R side) (total : ∀ z, ∃ y, R z y)
    {A : Board p.side} (fill : boards p A) : Exact p.rule A p.base := by
  obtain ⟨z,rfl⟩ := h.complete.cube.onto A fill
  obtain ⟨y,yes⟩ := total z
  have e := (h.complete.standard h.valid).exact ⟨z,y,yes⟩ z 0
  have nearest : Nearest R z 0 :=
    ⟨⟨z,y,yes,ham_refl _⟩,fun _ _ _ => Nat.zero_le _⟩
  simpa using e.mpr nearest

theorem common (h : Oriented p R side) (total : ∀ z, ∃ y, R z y) (i : Bool) :
    Common p.blank (boards p) i ↔ ∀ z, ∃ y, R z y ∧ side y = i := by
  constructor
  · intro all z
    obtain ⟨x,ok⟩ := total z
    have reach := (h.complete.standard h.valid).reach ⟨z,x,ok⟩ z
    exact (h.via_zero _ ⟨x,ok⟩ _).mp (all _ (h.complete.cube.ok z) reach)
  intro yes A fill _
  obtain ⟨z,rfl⟩ := h.complete.cube.onto A fill
  exact (h.via_zero _ (total z) _).mpr (yes z)

#print axioms equal_length
#print axioms common
end Oriented

theorem common_assignment (f : Statement m (Fin r)) (i : Bool) :
    (∀ z, ∃ iy, Directed (commonForm f) z iy ∧ iy.1 = i) ↔
      i = true ∧ ∀ x, ∃ y, Holds f x y := by
  constructor
  · intro select
    have point (z : Bits (m+1)) : ∃ y, Directed (commonForm f) z (i,y) := by
      obtain ⟨⟨j,y⟩,ok,same⟩ := select z
      change j = i at same
      exact ⟨y,same ▸ ok⟩
    have first : i = true := by
      obtain ⟨_,yes⟩ := point (cat (zeros m) zero1)
      cases i
      · simp [common_iff,zero1,bit] at yes
      rfl
    refine ⟨first,?_⟩
    intro x
    obtain ⟨y,yes⟩ := point (cat x one1)
    exact ⟨y,by simpa [common_iff,first,one1,bit] using yes⟩
  rintro ⟨rfl,all⟩ z
  obtain ⟨y,ok⟩ := all (headPart m 1 z)
  exact ⟨(true,y),by simp [common_iff,ok],rfl⟩

theorem Braid.common {f : Statement m (Fin r)} (b : Braid.DirectionOf (commonForm f)) :
    ∃ p : Panel (m+1), p.side ≤ extent (m+1) r (f.size+12) ∧ Complete p ∧
      Number (boards p) (2^(m+1)) ∧
      (∀ A, boards p A → Exact p.rule A p.base) ∧
      (∀ i, Common p.blank (boards p) i ↔ i = true ∧ ∀ x, ∃ y, Holds f x y) ∧
      ((∃ i, Common p.blank (boards p) i) ↔ ∀ x, ∃ y, Holds f x y) := by
  obtain ⟨p,size,h⟩ := Braid.direction b
  rw [common_size] at size
  have total : ∀ z, ∃ y, Directed (commonForm f) z y := fun z => ⟨_,common_default f z⟩
  have eq (i : Bool) := (h.common total i).trans (common_assignment f i)
  exact ⟨p,size,h.complete,h.complete.cube.countAll,fun _ => h.equal_length total,eq,
    fun ⟨i,c⟩ => ((eq i).mp c).2,fun all => ⟨true,(eq _).mpr ⟨rfl,all⟩⟩⟩

#print axioms Braid.common

end Grid
