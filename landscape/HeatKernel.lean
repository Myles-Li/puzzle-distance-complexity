/-
SPDX-License-Identifier: MIT
单拍转移的统一入口。直接从四方向后继表重新计算系数，核对越界和拒绝均计为原地停留。
-/
import HeatTransition
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Heat
set_option maxHeartbeats 1400000
variable {n A B L mass h k j : Nat} {x y : Normal n} {ys : List (Normal n)}
  {f : Normal n → Nat}
variable {V : List (Normal n)} {a b : Nat}

def moves (x : Normal n) (coin : Bool) :=
  (adjacent n x).filter (fun y => decide (coin=true ∨ score n y<score n x))

theorem move_iff (x y : Normal n) (coin : Bool) :
    y∈moves x coin ↔ RealEdge n x y ∧ (coin=true ∨ score n y<score n x) := by
  simp only [moves,List.mem_filter,standard_edges n x y,decide_eq_true_eq]

theorem moves_clean (x : Normal n) (coin : Bool) : Distinct (moves x coin) := by
  apply Ink.fresh_filter
  unfold adjacent Sliding.neighbors
  split
  · refine OptimalSearch.distinct_image ?_ ?_
    · intro _ _ e;exact congrArg Prod.snd e
    apply Ink.fresh_filter
    simp [Sliding.dirs,Distinct]
    omega
  trivial

theorem all_moves (h : FullSet V) (mx : x∈V) (coin : Bool) :
    sum V (accept x coin)=(moves x coin).length := by
  have mem (y) : y∈V.filter (allowed x coin) ↔ y∈moves x coin := by
    rw [List.mem_filter,allow_iff,move_iff]
    exact ⟨And.right,fun p => ⟨(h.2 y).mpr (advance ((h.2 x).mp mx) p.1),p⟩⟩
  rw [show sum V (accept x coin)=(V.filter (allowed x coin)).length from
    (filter_count V (allowed x coin)).1]
  exact Nat.le_antisymm (length_le (Ink.fresh_filter _ h.1) (fun y => (mem y).1))
    (length_le (moves_clean _ _) (fun y => (mem y).2))

theorem coeff_directions (h : FullSet V) (mx : x∈V) (y : Normal n) (coin : Bool) :
    coeff V x y coin=if x=y then 4-(moves x coin).length
      else if allowed x coin y then 1 else 0 := by
  rw [coeff,all_moves h mx]
  rfl

theorem holds_on_rejection (h : FullSet V) (mx : x∈V) (coin : Bool) :
    coeff V x x coin + (moves x coin).length=4 := by
  have b := accepted_bound h.1 x coin
  rw [all_moves h mx] at b
  rw [coeff_directions h mx,if_pos rfl,Nat.sub_add_cancel b]

#print axioms all_moves
#print axioms coeff_directions
#print axioms holds_on_rejection
#print axioms stochastic
#print axioms balance
#print axioms positive
#print axioms frozen
#print axioms goal_in
#print axioms goal_score
end Geo.Basin.Heat

