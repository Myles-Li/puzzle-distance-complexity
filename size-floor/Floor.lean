-- SPDX-License-Identifier: MIT
-- Whitmore 记录的逐阶下界（OEIS A087725）及其对曼哈顿估计的推论。
import ReadPath
import Reach
namespace SizeFloor
open SlideCore Freight SharedLine

-- 任意覆盖所有可解局面的步数上界，都必须覆盖可解的半转局面。
theorem whitmore {n d : Nat} (hn : 3 ≤ n) (h : SlideCore.Major n d) :
    n^3+n^2 ≤ d+2*n+2 := by
  obtain ⟨A,s,e⟩ := reach hn
  exact halfFloor (by omega) e (h A Freight.origin s)

-- 目标固定，空格在右下角。D(n) 对每个 n≥3 都严格大于 n³。
theorem strictCube {n : Nat} (hn : 3 ≤ n) :
    ∃ d, MaxGoal n d ∧ (∀ t, MaxGoal n t → t=d) ∧
      n^3+n^2-2*n-2 ≤ d ∧ n^3 < d := by
  obtain ⟨d,h,u,_⟩ := cubic (by omega : 2≤n)
  have l := whitmore hn h.1
  have s := Nat.mul_le_mul_right n hn
  rw [Nat.pow_two] at l
  rw [Nat.pow_two]
  exact ⟨d,h,u,by omega,by omega⟩

-- 半转使每块都到中心对称格，位移总和还须扣去空格的 2n-2。
theorem exactMD {n : Nat} {A : Board} (hn : 0 < n)
    (h : ∀ p, inside n p → A p = spin n p) :
    md n A origin + (2*n-2) + n*(n%2) = n^3 := by
  let z := fun i => if square n i=origin then 2*n-2 else 0
  have er : total (n*n) z = 2*n-2 := by
    have hi := pick_one (square_sep n) origin (2*n-2)
    have lo := value_below (F:=z) 0 (Nat.mul_pos hn hn)
    have vz : z 0 = 2*n-2 := by simp [z, square, origin]
    rw [vz] at lo
    exact Nat.le_antisymm hi lo
  have s : md n A origin + total (n*n) z = Whole n (rad2 n) := by
    unfold md Whole
    rw [← total_add]
    apply total_change
    intro i hi
    have inb := square_inside hi
    by_cases eq : square n i=origin
    · simp [z, eq, rad2, rad, origin]
      omega
    · simp only [z, if_neg eq, Nat.add_zero, h _ inb, spin_dist inb]
  rw [← er, s, sum_rad2, Nat.pow_succ, Nat.pow_two]

-- 至少一族输入即使取真正最短解，也比其自己的曼哈顿和多至少 n²−4 步。
-- 这是 d-M 的下界。不对具体算法的 L-d 声称正下界。
theorem unavoidable {n : Nat} (hn : 3 ≤ n) :
    ∃ A d, (∀ p, inside n p → A p = spin n p) ∧ Finishing.Best n A origin d ∧
      md n A origin + n^2 + n*(n%2) ≤ d + 4 := by
  obtain ⟨A,⟨k,r⟩,e⟩ := reach hn
  obtain ⟨d,best⟩ := Finishing.exists_best r
  have l := halfFloor (by omega) e best.1
  have m := exactMD (n:=n) (A:=A) (by omega) e
  exact ⟨A,d,e,best,by omega⟩

#print axioms whitmore
#print axioms strictCube
#print axioms exactMD
#print axioms unavoidable
end SizeFloor
