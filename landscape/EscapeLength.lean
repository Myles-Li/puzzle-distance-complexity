/-
SPDX-License-Identifier: MIT
到任意严格低分盘的最短距离。单步分差至多一，故最短见证的最后一步恰从初值降一。
最坏值线性，并在同一起点可达的阶乘族上同时达到线性下界。
-/
import EscapePlay
import BasinHeight
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Exit
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

def First (n : Nat) (x : Normal n) (k : Nat) :=
  (∃ y, Walk (RealEdge n) x k y ∧ score n y<score n x) ∧
  ∀ y l, l<k → Walk (RealEdge n) x l y → score n x≤score n y

theorem Drop.first (a : Drop n x k) : ∃ l, l≤k ∧ First n x l := by
  induction k using Nat.strongInductionOn with
  | ind k ih =>
    obtain ⟨y,l,le,p,gain⟩ := a
    by_cases shorter : ∃ j, j<l ∧ Drop n x j
    · obtain ⟨j,less,drop⟩ := shorter
      obtain ⟨v,h,e⟩ := ih j (by omega) drop
      exact ⟨v,by omega,e⟩
    refine ⟨l,le,⟨y,p,gain⟩,?_⟩
    intro z j h path
    exact Nat.le_of_not_lt (fun low => shorter ⟨j,h,z,j,Nat.le_refl _,path,low⟩)

theorem First.last (a : First n x k) :
    ∃ y z l, k=l+1 ∧ Walk (RealEdge n) x l y ∧ RealEdge n y z ∧
        score n y=score n x ∧ score n z+1=score n x := by
  obtain ⟨⟨z,path,lower⟩,limit⟩ := a
  cases path with
  | root => omega
  | @snoc l y z prior edge =>
    have h := limit y l (Nat.lt_succ_self _) prior
    have k := score_step edge
    exact ⟨y,z,l,rfl,prior,edge,by omega,by omega⟩

theorem First.small (a : First n x k) (limit : Drop n x l) : k≤l := by
  obtain ⟨y,t,short,path,gain⟩ := limit
  exact Nat.le_of_not_lt (fun h => Nat.not_le_of_lt gain (a.2 y t (by omega) path))

theorem all (size : 5≤n) (ok : Solvable n x) (diff : x≠rowGoal n) :
    ∃ k, First n x k ∧ 0<k ∧ k≤67596*n := by
  obtain ⟨k,le,h⟩ := (linear size ok diff).first
  obtain ⟨_,_,_,eq,_⟩ := h.last
  exact ⟨k,h,by omega,le⟩

theorem worst {R d : Nat} (size : 5≤n) (a : Trap n R d s x) :
    ∃ k, First n x k ∧ 2*R+1≤k ∧ k≤5984*n := by
  have off : x.2≠(rowGoal n).2 := by rw [a.corner]; simp [rowGoal];omega
  obtain ⟨k,le,h⟩ := (unanchored size a.solvable off).first
  obtain ⟨y,p,gain⟩ := h.1
  have cost := a.escape_cost _ _ gain p
  exact ⟨k,h,by omega,le⟩

theorem lengths (large : 512≤n) :
    15*n≤16*barrier n ∧
    (∀ x, Solvable n x → x≠rowGoal n → ∃ k, First n x k ∧ 0<k ∧ k≤67596*n) ∧
    ∃ x, Solvable n x ∧ x≠rowGoal n ∧
      ∃ k, First n x k ∧ 2*barrier n+1≤k ∧ k≤5984*n := by
  obtain ⟨pos,_,deep,_,_,_,_,_,_,_,_,traps,_⟩ := fixed_landscape large
  have a := traps ⟨0,pos⟩
  exact ⟨deep,fun _ ok h => all (by omega) ok h,_,a.solvable,a.unsolved,worst (by omega) a⟩

#print axioms First.last
#print axioms all
#print axioms worst
#print axioms lengths
end Geo.Basin.Exit
