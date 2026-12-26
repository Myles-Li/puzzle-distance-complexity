-- SPDX-License-Identifier: MIT
import SlideSign
import GridMask

/-!
有限支撑置换的复合符号。采用已有的自然数坐标置换库，
只需给出有限支撑表，不要求外部群库。
-/
namespace LoopLock.Odd
open SlideCore.Finishing PuzzleLogic
variable {L K : List SlideCore.Cell} {B C : SlideCore.Board}

theorem even_id (L : List SlideCore.Cell) : sign L id=false := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [sign,fix,ih]

theorem comp_inj (b : Inj B) (c : Inj C) : Inj (B ∘ C) :=
  fun {_ _} h => c (b h)

theorem comp_on (b : On L B) (c : On L C) : On L (B ∘ C) := by
  intro x h
  by_cases e : C x=x
  · exact b x (fun f => h ((congrArg B e).trans f))
  exact c x e

theorem flipback {a b c : Bool} (h : (!a)=Bool.xor (!b) c) : a=Bool.xor b c := by
  cases a <;> cases b <;> cases c <;> trivial

theorem compose_aux (b : Inj B) (c : Inj C) (oc : On L C)
    (ob : On K B) (sub : ∀ x, x∈K → x∈L) :
    sign L (B ∘ C)=Bool.xor (sign L B) (sign L C) := by
  induction K generalizing B with
  | nil =>
    have e : B=id := by
      funext x
      exact Classical.byContradiction fun z => by have h := ob x z; cases h
    rw [e,even_id]
    exact (show ∀ x, x=Bool.xor false x by intro x; cases x <;> rfl) (sign L C)
  | cons x K ih =>
    obtain ⟨good,small⟩ := fix_good b ob
    have recEq := ih good small (fun y m => sub y (List.mem_cons.mpr (.inr m)))
    by_cases e : B x=x
    · rw [fix,e,rename_self] at recEq
      exact recEq
    have hx := sub x (List.mem_cons_self _ _)
    have onL : On L B := fun y d => sub y (ob y d)
    have hy := onL (B x) (b.moved e)
    have left := sign_flip (comp_inj b c) (comp_on onL oc) hx hy (Ne.symm e)
    have right := sign_flip b onL hx hy (Ne.symm e)
    rw [show fix x B ∘ C=rename x (B x) (B ∘ C) by rfl,left,fix,right] at recEq
    exact flipback recEq

theorem compose (b : Inj B) (c : Inj C) (ob : On L B) (oc : On L C) :
    sign L (B ∘ C)=Bool.xor (sign L B) (sign L C) :=
  compose_aux b c oc ob (fun _ m => m)

#print axioms compose

end LoopLock.Odd
