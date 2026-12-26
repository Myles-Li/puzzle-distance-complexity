/-
SPDX-License-Identifier: MIT
把第一列顶端 m+1 个标签循环上移一格。m 为偶数时，空格固定，
该置换由真实滑步可达。后续从同一个起点出发，沿第一列复原顶部。
-/
import GeoDistant
import GeoRibbon
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1000000
variable {m n : Nat}

def spin (m : Nat) (v : XY) :=
  if v.2=1 ∧ v.1=1 then ((m:Int)+1,1)
  else if v.2=1 ∧ 2≤v.1 ∧ v.1≤(m:Int)+1 then (v.1-1,1) else v

theorem spin_zero : spin 0=id := by
  funext v
  simp only [spin,Int.ofNat_zero,Int.zero_add]
  split
  · apply Prod.ext <;> simp only [id_eq] <;> omega
  split
  · exfalso
    omega
  rfl

theorem spin_next (m : Nat) : spin (m+1)=fun v =>
    swap ((m:Int)+1,1) ((m:Int)+2,1) (spin m v) := by
  funext v
  rcases v with ⟨r,c⟩
  by_cases col : c=1
  · subst c
    by_cases one : r=1
    · subst r
      simp [spin,swap]
      omega
    simp only [spin,swap,one,and_false,if_false,true_and,Int.ofNat_add,Int.ofNat_one]
    by_cases last : r=(m:Int)+2
    · rw [if_pos (by omega),if_neg (show ¬(2≤r ∧ r≤(m:Int)+1) by omega)]
      simp only [Prod.mk.injEq,and_true]
      rw [if_neg (by omega),if_pos last]
      simp only [Prod.mk.injEq,and_true]
      omega
    by_cases old : 2≤r ∧ r≤(m:Int)+1
    · rw [if_pos (by omega),if_pos old]
      simp only [Prod.mk.injEq,and_true]
      rw [if_neg (by omega),if_neg (by omega)]
    rw [if_neg (by omega),if_neg old]
    simp only [Prod.mk.injEq,and_true]
    rw [if_neg (by omega),if_neg last]
  simp [spin,swap,col]

theorem spin_word (fit : m+1≤n) : Word n m (spin m) := by
  induction m with
  | zero => rw [spin_zero]; exact .nil
  | succ m ih =>
    rw [spin_next]
    exact (ih (by omega)).push (by simp [InBoard]; omega)
      (by simp [InBoard]; omega) (by simp)

def source (n m : Nat) := image (spin m) (rowGoal n)

theorem source_blank (large : 5≤n) : (source n m).2=((n:Int),(n:Int)) := by
  have ne : (n:Int)≠1 := by omega
  simp [source,image,spin,rowGoal,ne]

theorem source_arrive (large : 5≤n) (fit : m+1≤n) (even : m%2=0) :
    Arrive n (rowGoal n) (source n m) := by
  have ok : Even n (spin m) := ⟨m,_,spin_word fit,even,fun _ _ => rfl⟩
  exact ok.execute large (goal_full (by omega)) (source_blank large)

#print axioms source_arrive
end Geo.Basin
