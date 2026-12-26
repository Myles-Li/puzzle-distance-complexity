-- SPDX-License-Identifier: MIT
-- 电路门数也给出实际盘边长的下界。使角格距离界在公式增长时达到 (1-o(1))n。
import TileRate
namespace TileNet.Formula
open AIG DirectedTRVB PuzzleLogic Physical TileCharge TileNet.Frame
variable {I : Type} [DecidableEq I] (q : Form I)

theorem minimum {J : Type} (x : J) (f : Form J) :
    f.size≤(Chip.compile x f).gates.seq.length := by
  induction f with
  | lit _ | atom _ => exact Nat.le_refl _
  | op _ _ _ p r =>
    rw [Chip.compile,Form.size,(Chip.binary_cost _ _ _ _).1]
    omega

theorem many : q.size≤(chip q).gates.seq.length := by
  have e := minimum 0 (compact q)
  rw [compact,Form.rename_size] at e
  exact e

def sideLength := AIG.Frame.side (Guard.circuit (chip q).net) (rows q) (columns q) none

theorem lower_side : 7100+3900*(q.size:Int)≤sideLength q := by
  have e := many q
  unfold sideLength AIG.Frame.side RibbonLayout.frameBound RibbonLayout.H
  simp only [ports,rows,columns,FormulaCompile.option,List.length_cons,List.length_map,
    keys,enumFin,indices_length]
  omega

theorem lower_fee : 999992*q.size≤Site.fee (draw q)+100 := by
  have m := many q
  have n := closedEq (draw q).q
  simp only [columns,FormulaCompile.option,List.length_cons,List.length_map] at n
  unfold Site.fee DirectedTRVB.count
  omega

theorem actual :
    (puzzle q).n = (Site.fee (draw q)+100)*(2600*(sideLength q).toNat)+17 := by
  change Site.width (draw q) 0=_
  rw [Site.width_expression]
  change 1300*_*(2*(sideLength q).toNat)+17=_ 
  rw [Nat.mul_comm 1300,Nat.mul_assoc,← Nat.mul_assoc 1300]

theorem gigantic :
    10139918880000*(q.size*q.size) ≤ (puzzle q).n := by
  have s := lower_side q
  have equal := Int.toNat_of_nonneg (show 0≤sideLength q by omega)
  have h := Nat.mul_le_mul (lower_fee q) (Nat.mul_le_mul_left 2600
    (show 3900*q.size ≤ (sideLength q).toNat by omega))
  rw [←Nat.mul_assoc 2600,Nat.mul_mul_mul_comm] at h
  rw [actual]
  exact Nat.le_trans h (Nat.le_add_right _ _)

theorem relative {D : Nat}
    (far : ((puzzle q).n : Int) ≤ D+9100*Site.stride (draw q)) :
    (710+390*q.size)*((puzzle q).n-D)≤7*(puzzle q).n := by
  have s := lower_side q
  have equal := Int.toNat_of_nonneg (show 0≤sideLength q by omega)
  unfold Site.stride at far
  have p : (puzzle q).n-D ≤ 182000*(Site.fee (draw q)+100) := by omega
  have e := Nat.mul_le_mul (show 710+390*q.size≤(sideLength q).toNat/10 by omega) p
  have u := Nat.mul_le_mul_left (Site.fee (draw q)+100)
    (show 182000*((sideLength q).toNat/10)≤7*(2600*(sideLength q).toNat) by omega)
  rw [Nat.mul_left_comm _ 7] at u
  rw [Nat.mul_comm 182000,Nat.mul_left_comm, Nat.mul_comm _ 182000] at e
  refine Nat.le_trans e (Nat.le_trans u ?_)
  rw [actual]
  omega

#print axioms many
#print axioms gigantic
#print axioms relative
end TileNet.Formula


