/-
SPDX-License-Identifier: MIT
对任意边长，只在左上角循环移动三张牌，空格留在右下角。初值恒为四。
将空格移到 (2,2)，在方格上绕行一次后原路退回即可形成该盘。
-/
import TinyVolume
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}


def D (n : Nat) := 2*n-4
def focus (n : Nat) : XY := ((n:Int)-1,(n:Int)-1)
def tiny (n : Nat) := patch (rowGoal n) (focus n)

theorem ready (big : 3≤n) :
    InBoard n (focus n) ∧ InBoard n (far (focus n)) ∧ md (1,1) (focus n)=D n := by
  simp only [InBoard,focus,far,md,D]
  omega

theorem arrange (n : Nat) :
    tiny n=image (swap (1,1) (1,2)) (image (swap (2,1) (1,1)) (rowGoal n)) := by
  have e : mirror n (east (focus n))=(2,1) := by simp [mirror,east,focus];omega
  have u : mirror n (south (focus n))=(1,2) := by simp [mirror,south,focus];omega
  have f : mirror n (far (focus n))=(1,1) := by simp [mirror,far,focus];omega
  rw [tiny,patch_eq,e,u,f]

theorem corner (big : 3≤n) : (tiny n).2=(rowGoal n).2 := patch_home rfl (ready big).1

theorem route (big : 3≤n) : Walk (RealEdge n) (tiny n) (2*D n+4) (rowGoal n) := by
  obtain ⟨ha,hf,len⟩ := ready big
  have p := apply_patch (goal_full (show 0<n by omega)) rfl ha hf
  rw [len,show D n+4+D n=2*D n+4 by omega] at p
  exact reverse_path p

theorem solved (big : 3≤n) : Solvable n (tiny n) :=
  ⟨walk_full (goal_full (by omega)) (reverse_path (route big)),_,route big⟩

theorem support (n : Nat) (i : Number n) (off : (tiny n).1 i≠(rowGoal n).1 i) :
    ((tiny n).1 i).1+((tiny n).1 i).2≤3 := by
  rw [arrange] at off ⊢
  by_cases a : (rowGoal n).1 i=(2,1)
  · simp [a,image,swap]
  by_cases b : (rowGoal n).1 i=(1,1)
  · simp [b,image,swap]
  by_cases c : (rowGoal n).1 i=(1,2)
  · simp [c,image,swap]
  exact False.elim (off (by simp [image,swap,a,b,c]))

theorem four (big : 3≤n) : score n (tiny n)=4 := by
  have gt := goal_full (show 0<n by omega)
  obtain ⟨ha,hf,_⟩ := ready big
  have upper := patch_growth gt rfl ha hf
  rw [zero_score] at upper
  obtain ⟨a,A⟩ := gt.2 (1,1) (by simp [InBoard];omega) (by simp [rowGoal];omega)
  obtain ⟨b,B⟩ := gt.2 (1,2) (by simp [InBoard];omega) (by simp [rowGoal];omega)
  obtain ⟨c,C⟩ := gt.2 (2,1) (by simp [InBoard];omega) (by simp [rowGoal];omega)
  have ab : a≠b := by intro e; subst b; rw [A] at B; contradiction
  have ac : a≠c := by intro e; subst c; rw [A] at C; contradiction
  have bc : b≠c := by intro e; subst c; rw [B] at C; contradiction
  have clean : Distinct [a,b,c] := by simp [Distinct,ab,ac,bc]
  have low : total ([a,b,c].map (weight (rowGoal n) (tiny n))) ≤ score n (tiny n) :=
    sum_subset _ clean (fun v _ => complete_labels n v)
  have exactSum : total ([a,b,c].map (weight (rowGoal n) (tiny n)))=4 := by
    rw [arrange]
    simp only [total,List.map_cons,List.map_nil,weight,image,A,B,C]
    decide
  rw [exactSum] at low
  exact Nat.le_antisymm upper low

#print axioms route
#print axioms four
end Geo.Basin.Tiny
