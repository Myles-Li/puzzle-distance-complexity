-- SPDX-License-Identifier: MIT
import EditIsometry
import EditSlide
import EditLoopGap

/-! 同一份全图等距归约，直达两类拼图各自的真实解长预算。 -/
namespace Grid.Duo.Middle.Edition
open Physical PuzzleLogic SwitchCost
open Small (once)
open LoopLock.Quant (Accept)
open LoopLock.Quant.EditPad (pad)
variable {q r : Nat} {cs : LoopLock.SAT.Raw}

def relabel : Fin q ⊕ Fin r → Fin (q+1) ⊕ Fin r
  | .inl i => .inl (leftIdx 1 i)
  | .inr j => .inr j

def addBit (f : Statement q (Fin r)) : Statement (q+1) (Fin r) :=
  f.rename relabel

theorem add_length (f : Statement q (Fin r)) : (addBit f).size=f.size :=
  Form.rename_size _ f

theorem add_holds (f : Statement q (Fin r)) (x : Bits (q+1)) (y : Bits r) :
    Holds (addBit f) x y ↔ Holds f (trim x) y := by
  rw [Holds,Holds,addBit,Form.rename_eval]
  have e : (fun i => labels x y (relabel i))=
      labels (trim x) y := by
    funext i
    cases i <;> rfl
  rw [e]

theorem slide_centers (f : Statement q (Fin r)) (hq : 1≤q) :
    CenterRule (slideChart f hq once) (fun x => ∃ y, Holds f x y) := by
  intro x A a
  change plate f once (center 1 x)=A at a
  subst A
  rw [slide_test f hq once,read_center]
  exact ⟨fun e => e (fits once _),fun e _ => e⟩

theorem loop_centers (h : LoopLock.SAT.Three cs) (q : Nat) :
    CenterRule (loopChart q once h) (fun x => Accept cs x) := by
  intro x A a
  rw [loop_test h once a,read_center]
  exact ⟨fun e => e (fits once _),fun e _ => e⟩

theorem slide_universal (f : Statement q (Fin r)) (hq : 1≤q) :
    Straight (slideGraph (addBit f) once) ↔ Yes f := by
  refine universal (slideChart (addBit f) (by omega) once)
    (fun x => ∃ y, Holds f x y) ?_ hq
  intro w A a
  exact (slide_centers (addBit f) (by omega) w A a).trans
    (exists_congr (fun y => add_holds f w y))

theorem loop_universal (h : LoopLock.SAT.Three cs) (hq : 1≤q) :
    Straight (loopGraph (pad cs q 1) (q+1) 1) ↔ ∀ x : Bits q, Accept cs x := by
  have t := LoopLock.Quant.EditPad.three h q 1
  refine universal (loopChart (q+1) once t) (fun x => Accept cs x) ?_ hq
  intro w A a
  exact (loop_centers t _ w A a).trans (LoopLock.Quant.EditPad.accepts cs q 1 w)

#print axioms add_length
#print axioms add_holds
#print axioms slide_centers
#print axioms loop_centers
#print axioms slide_universal
#print axioms loop_universal

end Grid.Duo.Middle.Edition
