-- SPDX-License-Identifier: MIT

-- 满盘全集的列表顺序不会影响转移或命中概率。
import TempMove
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r : Nat} {V U : List (Normal n)} {x y : Normal n}

theorem exchange (h : FullSet V) (k : FullSet U) (f : Normal n → Nat) :
    sum V f=sum U f :=
  Nat.le_antisymm (sub h.1 k.1 (fun x m => (k.2 x).2 ((h.2 x).1 m)) f)
    (sub k.1 h.1 (fun x m => (h.2 x).2 ((k.2 x).1 m)) f)

theorem same_jump (h : FullSet V) (k : FullSet U) (mx : x∈V) (a b : Nat) (y : Normal n) :
    Heat.jump V a b x y=Heat.jump U a b x y := by
  have mu := (k.2 x).2 ((h.2 x).1 mx)
  simp only [Heat.jump,coeff_directions h mx,coeff_directions k mu]

theorem same_wins (h : FullSet V) (k : FullSet U) (mx : x∈V) (a b t : Nat) :
    wins V t x a b=wins U t x a b := by
  unfold wins
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [hit,hit]
    split
    · rfl
    refine Eq.trans ?_ (exchange h k _)
    apply same_sum
    intro y m
    rw [same_jump h k mx a b y,ih m]

#print axioms same_wins

end
end Geo.Basin.Temp

