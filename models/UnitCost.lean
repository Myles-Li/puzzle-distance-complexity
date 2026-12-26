-- SPDX-License-Identifier: MIT
-- 移动一格最多降低一单位编号牌曼哈顿和。接通任意可行解及真正最短解的加性质量保证。
import models.SharedBound
import SlideDiameter
namespace Freight
open SlideCore SharedLine SharedGrid

variable {n k m P : Nat} {A : Board} {a b : Cell}

def weight (A : Board) (a p : Cell) := if p=a then 0 else dist p (A p)

theorem point_weight (A : Board) (adj : dist a b=1) (p : Cell) :
    weight A a p ≤ weight (swap a b A) b (exchange a b p) + (if p=b then 1 else 0) := by
  have ab : a≠b := by intro e; subst b; simp [dist] at adj
  by_cases x : p=a
  · subst p; simp [weight]
  by_cases y : p=b
  · subst p
    have t := tri b a (A b)
    rw [dist_symm b a,adj] at t
    simp [weight,swap,exchange,ab,x]
    omega
  simp [weight,exchange,swap,x,y]

theorem md_edge (A : Board) (ha : inside n a) (hb : inside n b) (adj : dist a b=1) :
    md n A a ≤ md n (swap a b A) b + 1 := by
  let f := fun i => exchange a b (square n i)
  have d : Sep (n*n) f := by
    intro i j hi hj h
    have t := congrArg (exchange a b) h
    simp only [f,exchange_twice] at t
    exact square_sep _ _ _ hi hj t
  have valid (i) (hi : i<n*n) : inside n (f i) := exchange_ok ha hb (square_inside hi)
  have known := below_whole d valid (weight (swap a b A) b)
  have s := total_mono (n*n) (f:=fun i => weight A a (square n i))
    (g:=fun i => weight (swap a b A) b (f i) + (if square n i=b then 1 else 0))
    (fun i _ => point_weight A adj (square n i))
  rw [total_add] at s
  exact Nat.le_trans s (Nat.add_le_add known (pick_one (square_sep n) b 1))

theorem md_run {B : Board} (r : Run n A B a b m) : md n A a ≤ md n B b + m := by
  induction r with
  | stop => omega
  | @step X _ _ _ _ _ ha hb h _ ih =>
    have := md_edge X ha hb h
    omega

theorem md_lower (r : Run n A id a b m) : md n A a ≤ m := by
  have h := md_run r
  have z : md n id b=0 := by simp [md,Whole,dist,zero_total]
  rw [z,Nat.zero_add] at h
  exact h

-- 对一至四阶使用可解盘的有限编码计数。全尺寸使用统一常数。
def overhead (P : Nat) := factor 500000 P + 2^64

theorem every_size (place : Placement P) (rt : Root n k) (sol : SlideCore.Solvable n A a) :
    Run n A id a (corner n) (md n A a + overhead P*(n*n*k)) := by
  by_cases big : 5≤n
  · apply (all_bound delivery place big rt sol).weaken
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
  have hn : 0<n := by
    obtain ⟨_,r⟩ := sol
    have := r.src.1
    omega
  have hk : 0<k := by
    have hi := rt.2
    by_cases z : k=0
    · subst k; simp at hi; omega
    omega
  have sz := Nat.mul_le_mul (by omega : n≤4) (by omega : n≤4)
  have hi := Nat.le_trans (Nat.pow_le_pow_left sz (n*n))
    (Nat.pow_le_pow_right (by decide : 0<4*4) sz)
  have pos := Nat.mul_pos (Nat.mul_pos hn hn) hk
  have low : 2^64 ≤ overhead P*(n*n*k) := Nat.le_trans
    (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ pos)
  exact (Finishing.finite_upper hn A a sol).weaken
    (Nat.le_trans hi (Nat.le_trans low (Nat.le_add_left _ _)))

theorem best_bounds (place : Placement P) (rt : Root n k) (best : Finishing.Best n A a m) :
    md n A a ≤ m ∧ m ≤ md n A a + overhead P*(n*n*k) :=
  ⟨md_lower best.1,best.2 _ (every_size place rt ⟨_,best.1⟩)⟩

theorem additive (place : Placement P) (rt : Root n k) (r : Run n A id a (corner n) m) :
    Run n A id a (corner n) (m + overhead P*(n*n*k)) :=
  (every_size place rt ⟨_,r⟩).weaken (Nat.add_le_add_right (md_lower r) _)

#print axioms md_lower
#print axioms every_size
#print axioms best_bounds
end Freight

