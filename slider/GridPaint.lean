-- SPDX-License-Identifier: MIT
import GridMachine
import HammingPaint

/-!
将工厂生成的整族真实棋盘交给补全和计数证明。两种原地三循环、
所有输入使用相同的普通方块以及固定根头，都由制造定理给出。
-/
namespace Grid
open TileCharge Physical SwitchCost PuzzleLogic
variable {m n : Nat}

theorem indices_eq (m : Nat) : order m = indices m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [order,indices,ih]

theorem toggle_eq (t : Mark) (z : Bool) : toggle t z = orient t z := rfl

namespace Family
variable {k : Kit} {w : Wires m} (a : Family w k n) {β : Pos n}

theorem head_eq (z : Bits m) : (a.root z).head = k.plan.head := by
  have expand (r : Kit) : r.plan.head = fun i => Upper.Corner.head (r.tip i) i := rfl
  change (a.kit z).plan.head = _
  rw [expand,expand]
  rfl

def paint : Paint a.root where
  plain := a.plain
  live := a.live
  heads z := (a.head_eq z).trans (a.head_eq _).symm
  bodies z := by
    rw [a.bodies,indices_eq]
    simp only [toggle_eq]

def gates (home : emb β = corner0) : Gates (a.input β) :=
  a.paint.gates (a.static home) a.cover

theorem listed (pin : Fin m → Bool → Nat)
    (left : ∀ i, w.left i = pin i false) (right : ∀ i, w.right i = pin i true)
    (z : Bits m) : Listed (a.root z) pin z := by
  refine ⟨a.plain,_,a.paint.bodies z,a.off z,a.on z,?_⟩
  intro i
  rw [show a.paint.live = a.live from rfl,← toggle_eq,a.want,left,right]
  cases z i <;> rfl

#print axioms paint
#print axioms gates
#print axioms listed
end Family
end Grid
