/-
SPDX-License-Identifier: MIT
三牌盘的高度、首次降分距离、最短解长及两种求解算法的精确阶。
首次降分距离的阶与必需最大升幅的阶均可用一个三循环作下界。
-/
import TinyCost
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}


theorem height_iff (big : 3≤n) (b : Nat) :
    (Escape n b (tiny n) ↔ 2*n-4≤b) ∧
    ((∃ k, Under n (score n (tiny n)+b+1) (tiny n) k (rowGoal n)) ↔ 2*n-4≤b) := by
  have goal : score n (rowGoal n)<score n (tiny n) := by rw [four big,zero_score];decide
  have solution (low : 2*n-4≤b) :
      ∃ k, Under n (score n (tiny n)+b+1) (tiny n) k (rowGoal n) :=
    ⟨_,(bounded big).weaken (by unfold D;omega)⟩
  have bound (esc : Escape n b (tiny n)) : 2*n-4≤b := by
    obtain ⟨y,k,better,path⟩ := esc
    exact Nat.le_of_not_lt (fun lt => strict big (k:=k) better (path.weaken (by unfold D;omega)))
  have fromGoal (hit : ∃ k, Under n (score n (tiny n)+b+1) (tiny n) k (rowGoal n)) :
      Escape n b (tiny n) := by
    obtain ⟨_,path⟩ := hit
    exact ⟨_,_,goal,path⟩
  exact ⟨⟨bound,fun low => fromGoal (solution low)⟩,⟨fun h => bound (fromGoal h),solution⟩⟩

theorem sharp (big : 3≤n) :
    Solvable n (tiny n) ∧ score n (tiny n)=4 ∧
    Exit.First n (tiny n) (4*n-7) ∧ Exact (RealEdge n) (tiny n) (rowGoal n) (4*n-4) ∧
    (∀ b, Escape n b (tiny n) ↔ 2*n-4≤b) ∧
    (∀ b, (∃ k, Under n (score n (tiny n)+b+1) (tiny n) k (rowGoal n)) ↔ 2*n-4≤b) := by
  rw [show 4*n-7=2*D n+1 by unfold D;omega,show 4*n-4=2*D n+4 by unfold D;omega]
  exact ⟨solved big,four big,first big,exact_solution big,fun b => (height_iff big b).1,
    fun b => (height_iff big b).2⟩

theorem extremes (big : 5≤n) :
    (∀ B, EscapeBound n B → 2*n-4≤B) ∧
    (∀ B, (∀ x, Solvable n x → x≠rowGoal n → Exit.Drop n x B) → 4*n-7≤B) ∧
    SolveBound n (2818*n) ∧ (∀ x, Solvable n x → x≠rowGoal n → Exit.Drop n x (67596*n)) := by
  have size : 3≤n := by omega
  have diff : tiny n≠rowGoal n := by
    intro e
    have t := four size
    rw [e,zero_score] at t
    contradiction
  exact ⟨fun _ h => (height_iff size _).1.mp (h _ (solved size) diff),
    fun _ h => (sharp size).2.2.1.small (h _ (solved size) diff),
    fun _ h => universal big h.1 h.2,fun _ => Exit.linear big⟩

theorem both (big : 16≤n) :
    (∀ early, (∃ k c r, EHC.Climb early (tiny n) (rowGoal n) k c r) ∧
      ∀ k c r, EHC.Climb early (tiny n) (rowGoal n) k c r →
        Exact (RealEdge n) (tiny n) (rowGoal n) k ∧ k=4*n-4 ∧ r=4 ∧
        2^(n-1)≤c ∧ c≤4^(4*n-6)+48) ∧
    (∃ C, Front.Run (tiny n) [] C ∧ Front.Done (tiny n) C) ∧
    (∀ C, Front.Run (tiny n) [] C → Front.Done (tiny n) C →
      Distinct C ∧ (n/16)^(n/16)<C.length ∧ C.length≤mass n (2*n+1)) ∧
    (∃ C, Improve.Run (tiny n) [] C ∧ Improve.Done (tiny n) C) ∧
    (∀ C, Improve.Run (tiny n) [] C → Improve.Done (tiny n) C →
      Distinct C ∧ (n/16)^(n/16)<C.length ∧ C.length≤mass n (2*n+1)) :=
  ⟨climb (by omega),greedy big⟩

#print axioms sharp
#print axioms extremes
#print axioms both
end Geo.Basin.Tiny
