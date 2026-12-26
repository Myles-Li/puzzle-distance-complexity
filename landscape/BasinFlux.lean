/-
SPDX-License-Identifier: MIT
把空格也算进坐标和，滑一步恰好交换两个格子。
若开始时空格在左上角，数字块总位移至少为空格的曼哈顿位移。
-/
import BasinWalk
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1000000
variable {n k : Nat} {x y z : Normal n}

def potential (v : XY) : Nat := v.1.natAbs + v.2.natAbs
def loadOf (n : Nat) (x : Normal n) : Nat :=
  total ((labels n).map (fun i => potential (x.1 i)))

theorem step_balance (e : RealEdge n x y) :
    loadOf n x+potential x.2=loadOf n y+potential y.2 := by
  obtain ⟨ok,_,_,move,i,hit⟩ := e
  have land : y.1 i=x.2 := by rw [move]; simp [scatter,hit]
  have rest (j : Number n) (ne : j≠i) : potential (x.1 j)=potential (y.1 j) := by
    have away : x.1 j≠y.2 := fun eq => ne (ok.unique _ _ (eq.trans hit.symm))
    rw [move]
    simp [scatter,away]
  have h := Belt.transfer (fun j => potential (x.1 j)) (fun j => potential (y.1 j))
    (labels n) (clean_labels n) i (complete_labels n i) rest
  dsimp only at h
  rw [land,hit] at h
  exact h

theorem balance (p : Walk (RealEdge n) x k y) :
    loadOf n x+potential x.2=loadOf n y+potential y.2 := by
  induction p with
  | root => rfl
  | snoc _ e ih => exact ih.trans (step_balance e)

theorem proper_end (start : Proper n x.1 x.2) (p : Walk (RealEdge n) x k y) :
    Proper n y.1 y.2 := by
  cases p with
  | root => exact start
  | snoc _ e => exact (edge_rev e).1

def displacement (n : Nat) (x y : Normal n) := manhattan (labels n) x y

theorem deficit (x y : Normal n) : loadOf n x≤loadOf n y+displacement n x y := by
  unfold loadOf displacement manhattan
  rw [←total_add]
  apply total_mono
  intro i _
  simp only [potential,weight,md]
  omega

theorem blank_cost (ok : Filled n x) (corner : x.2=(1,1)) (p : Walk (RealEdge n) x k y) :
    md x.2 y.2≤displacement n x y := by
  have eq := balance p
  have gap := deficit x y
  have bound := (proper_end ok.1 p).blank
  rw [corner] at eq ⊢
  simp only [potential,md] at eq ⊢
  unfold InBoard at bound
  omega

theorem zero_move (ok : Filled n x) (proper : Proper n y.1 y.2)
    (eq : displacement n x y=0) : y=x := by
  have same (i : Number n) : y.1 i=x.1 i := by
    have one := sum_subset (weight x y) (a:=[i]) (b:=labels n) ⟨by simp,trivial⟩
      (fun j _ => complete_labels n j)
    rw [List.map_cons,total,List.map_nil,total,Nat.add_zero] at one
    unfold displacement manhattan at eq
    rw [eq] at one
    unfold weight md at one
    exact Prod.ext (by omega) (by omega)
  refine Prod.ext (funext same) ?_
  by_cases e : y.2=x.2
  · exact e
  obtain ⟨i,hi⟩ := ok.2 _ proper.blank e
  exact False.elim (proper.apart i ((same i).trans hi))

#print axioms blank_cost
#print axioms zero_move
end Geo.Basin
