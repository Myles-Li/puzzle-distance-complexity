/-
SPDX-License-Identifier: MIT
逐标签曼哈顿和。一次真实滑步只让一项变化，绝对变化量至多一。
目标用 Fin (n²−1) 为标签，编号加一就是题面的数字。
-/
import GeoFlow
open ClearRows Parking OptimalSearch Belt.Reversed
namespace Geo
set_option maxHeartbeats 1000000
variable {T : Type} {x y t : Box T} {n k : Nat} {l : List T}

def weight (t x : Box T) (i : T) := md (t.1 i) (x.1 i)
def manhattan (l : List T) (t x : Box T) := total (l.map (weight t x))

theorem md_step (clean : Distinct l) (complete : ∀ i, i∈l) (e : RealEdge n x y) (t : Box T) :
    manhattan l t x ≤ manhattan l t y+1 := by
  obtain ⟨ok,_,near,move,i,hit⟩ := e
  have land : y.1 i=x.2 := by rw [move]; simp [scatter,hit]
  have same (j : T) (diff : j≠i) : weight t x j=weight t y j := by
    have away : x.1 j≠y.2 := fun eq => diff (ok.unique _ _ (eq.trans hit.symm))
    unfold weight
    rw [move]
    simp [scatter,away]
  have balance := Belt.transfer (weight t x) (weight t y) l clean i (complete i) same
  have shift : weight t x i≤weight t y i+1 := by
    unfold weight md
    rw [hit,land]
    unfold Adj at near
    omega
  unfold manhattan
  omega

theorem md_walk (clean : Distinct l) (complete : ∀ i, i∈l)
    (p : Walk (RealEdge n) x k y) (t : Box T) :
    manhattan l t x ≤ manhattan l t y+k := by
  induction p with
  | root => exact Nat.le_refl _
  | snoc _ e ih => have := md_step clean complete e t; omega

theorem md_zero (l : List T) (t : Box T) : manhattan l t t=0 := by
  have z : weight t t=fun _ => 0 := by funext i; simp [weight,md]
  rw [manhattan,z,total_zero]

theorem md_le (clean : Distinct l) (complete : ∀ i, i∈l) (p : Walk (RealEdge n) x k t) :
    manhattan l t x≤k := by
  have h := md_walk clean complete p t
  rwa [md_zero,Nat.zero_add] at h

def labels (n : Nat) : List (Number n) := Belt.indices (n*n-1)
def score (n : Nat) : Normal n → Nat := manhattan (labels n) (rowGoal n)

theorem clean_labels (n : Nat) : Distinct (labels n) := Belt.index_fresh _
theorem complete_labels (n : Nat) (i : Number n) : i∈labels n := all_indices i
theorem zero_score (n : Nat) : score n (rowGoal n)=0 := md_zero _ _

theorem score_step {v w : Normal n} (e : RealEdge n v w) :
    score n v≤score n w+1 := md_step (clean_labels n) (complete_labels n) e _

theorem score_le {v : Normal n} (p : Walk (RealEdge n) v k (rowGoal n)) :
    score n v≤k := md_le (clean_labels n) (complete_labels n) p

theorem score_on_route {v w : Normal n} {g h : Nat}
    (a : Walk (RealEdge n) v g w) (b : Walk (RealEdge n) w h (rowGoal n))
    (eq : g+h=score n v) : score n w=h := by
  have upper := score_le b
  have step : score n v≤score n w+g := md_walk (clean_labels n) (complete_labels n) a _
  omega

#print axioms score_step
#print axioms score_le
#print axioms score_on_route
end Geo
