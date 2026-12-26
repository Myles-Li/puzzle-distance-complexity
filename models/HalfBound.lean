-- SPDX-License-Identifier: MIT
-- 半转盘的真实位移下界，以及从逐盘加性预算到固定目标最坏距离的转换。
import models.HalfTurn
namespace Freight
open SlideCore SharedLine SharedGrid
variable {n k m P : Nat} {A : Board}

theorem almost_maximal (hn : 5≤n) (r : Ready n (n*n) A (leftPad n) (rightPad n)) :
    n^3 ≤ md n A origin + n*(n%2) + 2*n + 2 := by
  have lo : rad2 n (leftPad n) ≤ 2 := by simp only [rad2,rad,leftPad]; omega
  have hi : rad2 n (rightPad n) ≤ 2 := by simp only [rad2,rad,rightPad]; omega
  have z : rad2 n origin ≤ 2*n-2 := by simp only [rad2,rad,origin]; omega
  have cap := total_mono (n*n) (f:=fun i => rad2 n (square n i))
    (g:=fun i => weight A origin (square n i) + (if square n i=origin then 2*n-2 else 0) +
      (if square n i=leftPad n then 2 else 0) + (if square n i=rightPad n then 2 else 0)) (by
        intro i h
        dsimp only
        by_cases a : square n i=origin
        · rw [if_pos a,a]; omega
        by_cases b : square n i=leftPad n
        · rw [if_pos b,b]; omega
        by_cases c : square n i=rightPad n
        · rw [if_pos c,c]; omega
        rw [weight,if_neg a,r i h b c,spin_dist (square_inside h)]
        omega)
  rw [total_add,total_add,total_add] at cap
  have left := pick_one (square_sep n) (leftPad n) 2
  have right := pick_one (square_sep n) (rightPad n) 2
  have blank := pick_one (square_sep n) origin (2*n-2)
  have full := sum_rad2 n
  unfold Whole at full
  rw [Nat.pow_succ,Nat.pow_two]
  change n*n*n ≤ total (n*n) (fun i => weight A origin (square n i)) + n*(n%2) + 2*n + 2
  omega

theorem diameter_below (hn : 5≤n) (d : Major n m) :
    n^3 ≤ m+n*(n%2)+2*n+2 := by
  obtain ⟨A,s,r⟩ := half_turn hn
  have low := md_lower (d _ _ s)
  have high := almost_maximal hn r
  omega

theorem linear_loss (hn : 5≤n) (d : Major n m) : n^3 ≤ m+3*n+2 := by
  have l := diameter_below hn d
  have t := Nat.mul_le_mul_left n (show n%2 ≤ 1 by omega)
  rw [Nat.mul_one] at t
  omega

theorem radius_bounds (place : Placement P) (hn : 5≤n) (h : Root n k) :
    ∃ m, MaxGoal n m ∧ (∀ t, MaxGoal n t → t=m) ∧ n^3 ≤ m+3*n+2 ∧
      m+n*(n%2) ≤ n^3 + factor 500000 P*(n*n*k) := by
  obtain ⟨m,d,unique,_,_⟩ := cubic (by omega : 2≤n)
  refine ⟨m,d,unique,linear_loss hn d.1,?_⟩
  obtain ⟨A,a,best⟩ := d.2
  have high := best.2 _ (all_bound delivery place hn h ⟨_,best.1⟩)
  have low := md_ceiling (of_sol best.1) a
  omega

#print axioms linear_loss
#print axioms radius_bounds
end Freight


