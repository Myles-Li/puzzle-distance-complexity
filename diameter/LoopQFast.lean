-- SPDX-License-Identifier: MIT
-- 对同一组列逐条访问。保留访问顺序和列下降顺序，生成字与原定义逐项相同。
import LoopQFastH
namespace LoopLock.Quant.Program
open Family.Net Ternary
open SAT (Raw Three)
set_option maxHeartbeats 900000
variable {I : Type} {G : Family.Net I} {n : Int}

def direct (l : List Signal) (base pins : List Int) : Option Int → List Int → Word
  | a,[] => shiftAll a none 0 l []
  | a,v::vs =>
    shiftAll a (some v) 0 l [] ++
      (pushRows (rowsAt v 8 0 base ++ rowsAt v 1 (base.length*8) pins) ++
       direct l base pins (some v) vs)

theorem direct_eq (G : Family.Net I) (x : I → Bool) (ge : (G.size : Int)≤G.wideSide)
    (a : Option Int) (pi : List Int) :
    direct (G.signedCols x) G.base G.pins a pi=
      Ternary.route G.wideSide G.wideRows G.wideOwn (G.signedVec x G.wideSide)
        (profile G.wideSide (G.signedCols x) a) pi := by
  have s : ((G.signedCols x).length : Int)≤G.wideSide := by rw [signedCols_len]; exact ge
  induction pi generalizing a with
  | nil =>
    rw [direct,Ternary.route,vertical_eq _ s]
    rfl
  | cons v pi ih =>
    rw [direct,Ternary.route,vertical_eq _ s,ih,←fastRows_ok]
    rfl

def quick (G : Family.Net I) (x : I → Bool) (pi : List Int) : Word :=
  undo (direct (frozenCols G x) G.base G.pins none pi)

theorem quick_eq (G : Family.Net I) (x : I → Bool) (ge : (G.size : Int)≤G.wideSide)
    (pi : List Int) : quick G x pi=undo (G.wideEmit x pi) := by
  rw [quick,frozen_ok,direct_eq G x ge]
  rfl

def output (cs : Raw) {q : Nat} (x : Fin q → Bool) (pi : List Int) : Word :=
  quick (net cs q) x pi

theorem output_eq {cs : Raw} {q : Nat} (h : Three cs) (x : Fin q → Bool) (pi : List Int) :
    output cs x pi=emit cs x pi :=
  quick_eq _ _ (wideColumns (sound q h) (base_bound cs q)) _

def freeSteps (cs : Raw) {q d : Nat} (y : Guard.Word (Middle.dim q d)) : Word :=
  output (Middle.wrap cs q d) y (Middle.plainOrder cs y)

theorem freeSteps_ok {cs : Raw} {q d : Nat} (h : Three cs) (hd : 1≤d)
    {y : Guard.Word (Middle.dim q d)} (a : ¬Middle.Matches y) :
    LegalLength (Middle.wrap cs q d) y (freeSteps cs y) 0 := by
  rw [freeSteps,output_eq (Middle.three h q d)]
  exact automatic_ok h hd a

theorem corner_ok {cs : Raw} {q d : Nat} (h : Three cs) (hq : 1≤q) (hd : 1≤d) (b : Bool) :
    let y : Guard.Word (Middle.dim q d) := fun _ => b
    LegalLength (Middle.wrap cs q d) y (freeSteps cs y) 0 := by
  dsimp only
  rw [freeSteps,output_eq (Middle.three h q d)]
  exact end_ok h hq hd b

end LoopLock.Quant.Program
#print axioms LoopLock.Quant.Program.output
#print axioms LoopLock.Quant.Program.freeSteps
#print axioms LoopLock.Quant.Program.output_eq
#print axioms LoopLock.Quant.Program.freeSteps_ok
#print axioms LoopLock.Quant.Program.corner_ok

