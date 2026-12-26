-- SPDX-License-Identifier: MIT
-- k 个标准滑块盘共用一个阶梯环，严格解不存在的个数等于总超额的一半。
import StairBill
import StairEmpty
import MDStairMake
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled)
namespace MDStair
set_option maxHeartbeats 1200000
variable {k N D : Nat} {n : Fin k → Nat} {X : Puzzles n} {bad : Fin k → Bool}

theorem size_indices (k : Nat) : (Belt.indices k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Belt.indices,ih]

def cost (bad : Fin k → Bool) := tally (Belt.indices k) bad
def mass (X : Puzzles n) := total ((Belt.indices k).map (fun i => Geo.score (n i) (X i)))

def Ring.board {r : Nat} (R : Ring n N r) (X : Puzzles n) : Normal N :=
  R.pack X (Belt.indices k) R.base

structure Result (X : Puzzles n) (bad : Fin k → Bool) (A : Normal N) (d : Nat) : Prop where
  full : Filled N A
  blank : A.2=corner N
  short : ∀ j, Geo.weight (rowGoal N) A j≤2
  score : Geo.score N A=d+mass X
  backup : Walk (RealEdge N) A (Geo.score N A+2*k) (rowGoal N)
  best : Exact (RealEdge N) A (rowGoal N) (Geo.score N A+2*cost bad)

theorem Ring.finish (R : Ring n N) (ok : Legal X) (sol : Ring.Solves X bad)
    (stop : Ring.Stops X bad) (back : Ring.Solves X (fun _ => true)) :
    Result X bad (R.board X) (R.cells.length+1) := by
  obtain ⟨h,z⟩ := Ring.printed R.bare ok (Belt.index_fresh k)
  refine ⟨h.full,h.blank,h.short,z,?_,Ring.upper R.bare ok (Belt.index_fresh k) sol,
    fun _ p => Ring.lower R.bare ok (Belt.index_fresh k) (Nat.le_of_eq (size_indices _)) stop p⟩
  have q := Ring.upper R.bare ok (Belt.index_fresh k) back
  rw [tally_all,size_indices] at q
  exact q

theorem combined (n : Fin k → Nat) (D : Nat) (pos : 1≤k) (sides : ∀ i, 0<n i)
    (wide : ∀ i, n i+4*k+8≤D) {X : Puzzles n} (ok : Legal X) (sol : Ring.Solves X bad)
    (stop : Ring.Stops X bad) (back : Ring.Solves X (fun _ => true)) :
    Result X bad ((make n D pos sides wide).board X) (4*(k*D)) := by
  rw [←make_length n D pos sides wide]
  exact Ring.finish _ ok sol stop back

#print axioms Ring.finish
#print axioms combined
end MDStair
