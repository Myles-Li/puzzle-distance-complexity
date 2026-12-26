-- SPDX-License-Identifier: MIT
import GridCommon
import RibbonBlueprint

/-!
从布尔陈述本身出发，消去所有几何、管序、蓝图与可行性假设。
这些定理给出任意实例的存在、尺寸界和正确性。
不把存在性或 Lean 中的选择项视作多项式时间算法。
-/
namespace Grid
open Physical TileCharge PuzzleLogic SwitchCost TileNet.Frame
variable {m r : Nat}

def draw (f : Statement m (Fin r)) : Braid.LayoutOf f :=
  AIG.Frame.blueprint (rawLogic f).net (rawEnum m r) (rawLogic f).gates none

def route (f : Form (PuzzleLogic.Raw m r)) : Braid.DirectionOf f :=
  AIG.Frame.blueprint (control f).net (rawEnum m r) (control f).gates none

theorem from_formula (f : Statement m (Fin r)) :
    ∃ p : Panel m, p.side ≤ extent m r f.size ∧ Complete p ∧ p.Valid (Holds f) :=
  Braid.bounded (draw f)

theorem direction (f : Form (PuzzleLogic.Raw m r)) :
    ∃ p : Panel m, p.side ≤ extent m r f.size ∧ Oriented p (Directed f) Prod.fst :=
  Braid.direction (route f)

theorem common (f : Statement m (Fin r)) :
    ∃ p : Panel (m+1), p.side ≤ extent (m+1) r (f.size+12) ∧ Complete p ∧
      Number (boards p) (2^(m+1)) ∧
      (∀ A, boards p A → Exact p.rule A p.base) ∧
      (∀ i, Common p.blank (boards p) i ↔ i = true ∧ ∀ x, ∃ y, Holds f x y) ∧
      ((∃ i, Common p.blank (boards p) i) ↔ ∀ x, ∃ y, Holds f x y) :=
  Braid.common (route (commonForm f))

#print axioms from_formula
#print axioms direction
#print axioms common
end Grid
