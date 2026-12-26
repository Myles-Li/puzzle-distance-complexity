-- SPDX-License-Identifier: MIT
import GridSpace
import GridOffer

/-!
任意两张有相同目标空格的完整表，在全部补全可还原时，每个独立位至少占三格。
已有制板算法对任意位数都正好达到这个下界。
-/
namespace Grid.Space
open PuzzleLogic SwitchCost Physical
variable {m n r : Nat} {β : Pos n} {P Q : Board n}

theorem fixed_corner (p : Perm P) (q : Perm Q) (x : P β=β) (y : Q β=β)
    (all : ∀ A, Filled P Q A → Reach (ordinary β) A)
    (active : Number (fun i => P i≠Q i) r) :
    ∃ s, 3*s≤r ∧ Number (Filled P Q) (2^s) := by
  have h : Good β P Q := by
    intro A a
    obtain ⟨w,t⟩ := all _ a
    have cell : A β=β := (a.2 β).elim (fun e => e.trans x) (fun e => e.trans y)
    exact ⟨w,(move_iff cell _).mp t⟩
  exact capacity p q h active

theorem sharp (f : Statement m (Fin r)) :
    let p := Grid.compile f
    let L := p.board (zeros m)
    let R := p.board (ones m)
    Perm L ∧ Perm R ∧ Good p.blank L R ∧
    Number (fun x => L x≠R x) (3*m) ∧ Number (Filled L R) (2^m) := by
  have h := (Grid.compile_ok f).2.1
  refine ⟨closedPerm (h.reaches _),closedPerm (h.reaches _),?_,h.endpoints.1,h.cube.countAll⟩
  intro A a
  obtain ⟨z,rfl⟩ := h.cube.onto _ a
  exact h.reaches z

#print axioms fixed_corner
#print axioms sharp

end Grid.Space
