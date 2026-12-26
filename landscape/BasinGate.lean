/-
SPDX-License-Identifier: MIT
单开口行的必要绕行。第 r 行除第一列外都已就位，
某块的目标在 r 上方而它仍在下方，或它正堵住开口且空格在下方。
在挪开一块已经就位的行内数字前，状态不能脱离此条件。
-/
import BasinResult
open ClearRows Parking OptimalSearch Belt.Reversed
namespace Geo.Basin
set_option maxHeartbeats 1100000
variable {n m k : Nat} {x y : Normal n} {r : Int} {i j : Number n}

def crossbar (n : Nat) (x : Normal n) (r : Int) :=
  ∀ j, ((rowGoal n).1 j).1=r → 2≤((rowGoal n).1 j).2 → x.1 j=(rowGoal n).1 j

def held (n : Nat) (x : Normal n) (r : Int) (i : Number n) :=
  ((rowGoal n).1 i).1<r ∧ (r<(x.1 i).1 ∨ (x.1 i).1=r ∧ r<x.2.1)

def gate (n : Nat) (x : Normal n) (r : Int) :=
  2≤r ∧ r<n ∧ crossbar n x r ∧ ¬∀ i, ¬held n x r i

instance decGate (n : Nat) (x : Normal n) (r : Int) : Decidable (gate n x r) := by
  unfold gate crossbar held
  infer_instance

theorem single_hole (ok : Proper n x.1 x.2) (bar : crossbar n x r)
    (limit : r<n) (row : x.2.1=r) : x.2.2=1 := by
  have bound := ok.blank
  by_cases one : x.2.2=1
  · exact one
  have size : 0<n := by unfold InBoard at bound; omega
  have off : x.2≠(rowGoal n).2 := by
    intro eq
    rw [eq] at row
    simp only [rowGoal] at row
    omega
  obtain ⟨j,same⟩ := (goal_full size).2 _ bound off
  have stay := bar j (by rw [same]; exact row) (by rw [same]; unfold InBoard at bound; omega)
  exact False.elim (ok.apart j (stay.trans same))

theorem blocked_hole (ok : Proper n x.1 x.2) (bar : crossbar n x r)
    (limit : r<n) (trapped : held n x r i) (row : (x.1 i).1=r) : (x.1 i).2=1 := by
  have bound := ok.labeled i
  by_cases one : (x.1 i).2=1
  · exact one
  have size : 0<n := by unfold InBoard at bound; omega
  have off : x.1 i≠(rowGoal n).2 := by
    intro eq
    rw [eq] at row
    simp only [rowGoal] at row
    omega
  obtain ⟨j,same⟩ := (goal_full size).2 _ bound off
  have stay := bar j (by rw [same]; exact row) (by rw [same]; unfold InBoard at bound; omega)
  have e := ok.unique _ _ (stay.trans same)
  subst j
  unfold held at trapped
  rw [same] at trapped
  omega


theorem gate_iff : gate n x r ↔ 2≤r ∧ r<n ∧ crossbar n x r ∧ ∃ i, held n x r i := by
  unfold gate
  rw [Classical.not_forall]
  simp

theorem still_held (e : RealEdge n x y) (limit : r<n) (bar : crossbar n x r)
    (nextBar : crossbar n y r)
    (trapped : held n x r i) : held n y r i := by
  have near := e.2.2.1
  unfold Adj at near
  have token := blocked_hole e.1 bar limit trapped
  unfold held at trapped ⊢
  refine ⟨trapped.1,?_⟩
  rw [e.2.2.2.1,scatter]
  split
  · rename_i moves
    have a := congrArg Prod.fst moves
    omega
  rename_i away
  have notAt : ¬((x.1 i).1=r ∧ y.2.1=r) := by
    rintro ⟨row,new⟩
    have col := token row
    have zero := single_hole (edge_rev e).1 nextBar limit new
    exact away (Prod.ext (row.trans new.symm) (col.trans zero.symm))
  omega


theorem gate_loss (e : RealEdge n x y) (hit : x.1 j=y.2)
    (old : gate n x r) (lost : ¬gate n y r) :
    x.1 j=(rowGoal n).1 j ∧ ((rowGoal n).1 j).1=r := by
  obtain ⟨lo,hi,bar,i,blocked⟩ := gate_iff.mp old
  have change : ¬crossbar n y r := by
    intro still
    exact lost (gate_iff.mpr ⟨lo,hi,still,i,still_held e hi bar still blocked⟩)
  by_cases active : ((rowGoal n).1 j).1=r ∧ 2≤((rowGoal n).1 j).2
  · exact ⟨bar j active.1 active.2,active.1⟩
  exfalso
  apply change
  intro v row col
  have ne : v≠j := by intro eq; subst v; exact active ⟨row,col⟩
  have away : x.1 v≠y.2 := fun eq => ne (e.1.unique _ _ (eq.trans hit.symm))
  rw [e.2.2.2.1,scatter,if_neg away]
  exact bar v row col

theorem breaks_tile (e : RealEdge n x y) (hit : x.1 j=y.2)
    (fixed : x.1 j=(rowGoal n).1 j) : score n y=score n x+1 := by
  have land : y.1 j=x.2 := by rw [e.2.2.2.1]; simp [scatter,hit]
  have same (i : Number n) (ne : i≠j) :
      weight (rowGoal n) x i = weight (rowGoal n) y i := by
    have away : x.1 i≠y.2 := fun h => ne (e.1.unique _ _ (h.trans hit.symm))
    unfold weight
    rw [e.2.2.2.1]
    simp [scatter,away]
  have balance := Belt.transfer _ _ (labels n) (clean_labels n) j (complete_labels n j) same
  have zero : weight (rowGoal n) x j=0 := by simp [weight,md,fixed]
  have one : weight (rowGoal n) y j=1 := by
    rw [weight,land,←fixed,hit,md]
    have h := e.2.2.1
    unfold Adj at h
    omega
  rw [zero,one,Nat.add_zero] at balance
  exact balance.symm

theorem remains (e : RealEdge n x y) (fall : score n x=score n y+1)
    (before : gate n x r) : gate n y r := by
  obtain ⟨j,hit⟩ := e.2.2.2.2
  by_cases keep : gate n y r
  · exact keep
  have := breaks_tile e hit (gate_loss e hit before keep).1
  omega

#print axioms gate_loss
#print axioms remains
end Geo.Basin
