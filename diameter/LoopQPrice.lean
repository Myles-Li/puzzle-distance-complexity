-- SPDX-License-Identifier: MIT
-- 改写边表方向和点排列不影响任何顶点序的分段数，故可沿用有向模型中的见证。
import LoopQAdj
namespace LoopLock.Quant
open Network Sparse Family
open SAT (Truth Formula Raw Node Choice Three)
open SAT.Node Network.Pin
variable {q : Nat} (cs : Raw)


theorem chain_same (b : Fin q → Bool) (u : Int) (pi : List Int) :
    chain ((net cs q).edges b) u pi ↔ chain (wires cs b) u pi := by
  induction pi generalizing u with
  | nil => exact Iff.rfl
  | cons v pi ih => rw [chain,chain,adjacent_same,ih]

theorem path_same (b : Fin q → Bool) (pi : List Int) :
    path ((net cs q).edges b) pi ↔ path (wires cs b) pi := by
  cases pi with
  | nil => exact Iff.rfl
  | cons u pi => exact chain_same cs b u pi

theorem breaks_same (b : Fin q → Bool) (u : Int) (pi : List Int) :
    breaksFrom ((net cs q).edges b) u pi = breaksFrom (wires cs b) u pi := by
  induction pi generalizing u with
  | nil => rfl
  | cons v pi ih => simp only [breaksFrom,gap,adjacent_same,ih]

theorem pieces_same (b : Fin q → Bool) (pi : List Int) :
    pieces ((net cs q).edges b) pi = pieces (wires cs b) pi := by
  cases pi with
  | nil => rfl
  | cons u pi => exact congrArg (fun n : Nat => 1+n) (breaks_same cs b u pi)

theorem ord_same (q : Nat) (pi : List Int) :
    Order (net cs q).vs pi ↔ Order (pool cs q) pi := by
  have t := whole_order cs q
  exact ⟨fun h => ⟨h.diff,fun i => (h.members i).trans (t.members i)⟩,
    fun h => ⟨h.diff,fun i => (h.members i).trans (t.members i).symm⟩⟩

end LoopLock.Quant
#print axioms LoopLock.Quant.pieces_same
#print axioms LoopLock.Quant.ord_same

