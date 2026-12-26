-- SPDX-License-Identifier: MIT
-- 共享运输最终入口。无额外运输、匹配、可达性判据或归位原语假设。
import models.HalfBound
import sparse.PlacementRun
namespace Freight
open SlideCore SharedLine SharedGrid
variable {n k m : Nat} {A : Board} {a : Cell}

def K : Nat := 10001802528062
theorem constant_value : factor 500000 10000000=K := by decide

-- 给定任何可解的具体盘，先得实际滑步预算。M=md 排除空格。
theorem square_bound (hn : 5≤n) (rt : Root n k) (sol : SlideCore.Solvable n A a) :
    Run n A id a (corner n) (md n A a + K*(n*n*k)) := by
  rw [← constant_value]
  exact all_bound delivery placement hn rt sol

theorem pointwise (hn : 5≤n) (sol : SlideCore.Solvable n A a) :
    ∃ k, Root n k ∧ Run n A id a (corner n) (md n A a + K*(n*n*k)) := by
  obtain ⟨k,h⟩ := root_exists n
  exact ⟨k,h,square_bound hn h sol⟩

theorem order_five {c z : Nat} (rt : Root n k) (h : z ≤ c*(n*n*k)) :
    z^2 ≤ c^2*n^5 := by
  have sq : k^2 ≤ n := by rw [Nat.pow_two]; exact rt.1
  have upper := Nat.pow_le_pow_left h 2
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_two,← Nat.pow_mul] at upper
  have goal : (n^4)*k^2≤n^5 := by
    rw [show (5:Nat)=4+1 from rfl,Nat.pow_succ]
    exact Nat.mul_le_mul_left _ sq
  exact Nat.le_trans upper (Nat.mul_le_mul_left _ goal)

-- 最短解的余量以平方表述，避免实数库。前四阶另由有限状态编码给出统一常数。
theorem exact_range (hn : 5≤n) (opt : Finishing.Best n A a m) :
    md n A a ≤ m ∧ (m-md n A a)^2 ≤ K^2*n^5 := by
  obtain ⟨k,h,run⟩ := pointwise hn ⟨_,opt.1⟩
  exact ⟨md_lower opt.1,order_five h (Nat.sub_le_iff_le_add'.mpr (opt.2 _ run))⟩

theorem all_solved (opt : Finishing.Best n A a m) :
    md n A a ≤ m ∧ (m-md n A a)^2 ≤ (K+2^64)^2*n^5 := by
  obtain ⟨k,h⟩ := root_exists n
  obtain ⟨lo,hi⟩ := best_bounds placement h opt
  rw [overhead,constant_value] at hi
  exact ⟨lo,order_five h (Nat.sub_le_iff_le_add'.mpr hi)⟩

-- 固定右下角目标的最坏距离存在、唯一，下界仅丢线性项。
theorem worst_goal (hn : 5≤n) :
    ∃ m, MaxGoal n m ∧ (∀ t, MaxGoal n t → t=m) ∧ n^3 ≤ m+3*n+2 ∧
      (m-n^3)^2 ≤ K^2*n^5 := by
  obtain ⟨k,h⟩ := root_exists n
  obtain ⟨m,d,u,low,high⟩ := radius_bounds placement hn h
  rw [constant_value] at high
  exact ⟨m,d,u,low,order_five h (Nat.sub_le_iff_le_add'.mpr (Nat.le_trans (Nat.le_add_right _ _) high))⟩

#print axioms square_bound
#print axioms pointwise
#print axioms exact_range
#print axioms all_solved
#print axioms worst_goal
end Freight


