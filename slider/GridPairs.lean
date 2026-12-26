-- SPDX-License-Identifier: MIT
import RunFinite

/-!
两张可还原棋盘若空格都在同一角，且初盘不相同，至少有三格不同。
这里沿用 RunBridge 的真实滑步转换和 SlideParity 的置换符号不变量。
-/
namespace Grid.Space
open Physical Physical.Sync PuzzleLogic SlideCore.Finishing
variable {n : Nat} {β x y : Pos n} {A B : Physical.Board n}

theorem sorted (h : Reach (physical β) A) :
    ∃ k, SlideCore.Run n (extend A) id (point β) (point β) k := by
  obtain ⟨w,g⟩ := h
  have r := run (show Walk β A β w id β from g)
  rw [extend_id] at r
  exact ⟨w.length,r⟩

theorem not_pair (p : Reach (physical β) A) (q : Reach (physical β) (trade A x y))
    (ne : x≠y) : False := by
  obtain ⟨_,r⟩ := sorted p
  obtain ⟨_,s⟩ := sorted q
  rw [Physical.Sync.swap] at s
  obtain ⟨inj,cls,_⟩ := reached r
  have distinct : point x ≠ point y := fun h => ne (inject h)
  have first := painted_run r inj cls
  have second := painted_run s (inj.swap _ _) (cls.swap (inside x) (inside y))
  have left := (amem _ _ _).mpr (inj.image cls _ (inside x))
  have right := (amem _ _ _).mpr (inj.image cls _ (inside y))
  have flip := sign_flip inj (on_all cls) left right (fun h => distinct (inj h))
  have eq := second.trans first.symm
  unfold painted at eq
  rw [at_input inj,flip] at eq
  split at eq <;> simp at eq

theorem three (p : Reach (physical β) A) (q : Reach (physical β) B)
    (diff : A x ≠ B x) :
    ∃ y z, x≠y ∧ x≠z ∧ y≠z ∧ A y≠B y ∧ A z≠B z := by
  have a := closedPerm p
  have b := closedPerm q
  obtain ⟨y,xy⟩ := a.2 (B x)
  have i : x≠y := by intro h; subst y; exact diff xy
  have j : A y≠B y := fun h => i (b.1 _ _ (xy.symm.trans h))
  obtain ⟨z,xz⟩ := b.2 (A x)
  have k : x≠z := by intro h; subst z; exact diff xz.symm
  have l : A z≠B z := fun h => k (a.1 _ _ (xz.symm.trans h.symm))
  by_cases ne : y=z
  · subst z
    by_cases extra : ∃ u, x≠u ∧ y≠u ∧ A u≠B u
    · obtain ⟨u,e,f,g⟩ := extra
      exact ⟨y,u,i,e,f,j,g⟩
    have equal : trade A x y=B := by
      funext u
      by_cases hx : u=x
      · subst u
        simp [trade,xy]
      by_cases hy : u=y
      · subst u
        simp [trade,hx,xz]
      have eq : A u=B u := Classical.byContradiction
        (fun h => extra ⟨u,Ne.symm hx,Ne.symm hy,h⟩)
      simp [trade,hx,hy,eq]
    rw [← equal] at q
    exact False.elim (not_pair p q i)
  exact ⟨y,z,i,k,ne,j,l⟩

#print axioms sorted
#print axioms not_pair
#print axioms three

end Grid.Space
