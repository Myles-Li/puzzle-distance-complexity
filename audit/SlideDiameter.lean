-- SPDX-License-Identifier: MIT
-- 标准右下角目标，按每次相邻滑动计一步。所有 n≥2 的最大最短距离存在且唯一。
import SlideFinite
set_option maxHeartbeats 650000
namespace SlideCore
open Finishing
variable {n k d : Nat}

theorem cubic_large (hn : 5≤n) : Major n (24000*n^3) := by
  intro A a sol
  have w := sparse_finish (N:=0) hn sol (fun _ => (0,0)) (by simp [Nat.not_lt_zero]) (by simp [Nat.not_lt_zero])
  apply w.weaken
  rw [Nat.sub_zero,Nat.mul_add,Nat.mul_one, Nat.pow_succ,Nat.pow_two]
  have h : n*1≤n*(n*n) := Nat.mul_le_mul_left n (Nat.mul_pos (by omega) (by omega))
  rw [Nat.mul_one,← Nat.mul_assoc] at h
  rw [Nat.mul_assoc 12000,← Nat.mul_assoc n n n]
  omega

-- 2、3、4 阶只用有限状态粗界，原语无须扩到退化尺寸。
theorem cubic_all (hn : 2≤n) : Major n (2^64*n^3) := by
  by_cases h : 5≤n
  · exact fun A a s => (cubic_large h A a s).weaken
      (Nat.mul_le_mul_right (n^3) (by decide))
  intro A a s
  apply (finite_upper (by omega : 0<n) A a s).weaken
  have z := Nat.mul_le_mul (show n≤4 by omega) (show n≤4 by omega)
  have g := Nat.le_trans (Nat.pow_le_pow_left z (n*n))
    (Nat.pow_le_pow_right (by decide : 0<4*4) z)
  have p : 1≤n^3 := Nat.pow_pos (by omega)
  have d := Nat.mul_le_mul_left (2^64) p
  rw [Nat.mul_one] at d
  exact Nat.le_trans g d

def MaxGoal (n d : Nat) :=
  Major n d ∧ ∃ A a, Best n A a d

theorem major_exists (h : Major n k) : ∃ d, MaxGoal n d ∨ (d=0 ∧ ¬∃ A a, Solvable n A a) := by
  induction k with
  | zero =>
    by_cases e : ∃ A a, Solvable n A a
    · obtain ⟨A,a,s⟩ := e
      exact ⟨0,Or.inl ⟨h,A,a,h A a s,fun _ _ => Nat.zero_le _⟩⟩
    exact ⟨0,Or.inr ⟨rfl,e⟩⟩
  | succ k ih =>
    by_cases z : Major n k
    · exact ih z
    have ex : ∃ A a, Solvable n A a ∧ ¬Run n A id a (corner n) k := by
      apply Classical.byContradiction
      intro f; apply z; intro A a s
      exact Classical.byContradiction (fun bad => f ⟨A,a,s,bad⟩)
    obtain ⟨A,a,s,fail⟩ := ex
    exact ⟨k+1,Or.inl ⟨h,A,a,h A a s,fun _ u => Nat.lt_of_not_ge (fun d => fail (u.weaken d))⟩⟩

theorem max_i (h : MaxGoal n d) (u : Major n k) : d≤k := by
  obtain ⟨A,a,r,t⟩ := h.2
  exact t k (u A a ⟨d,r⟩)
theorem max_unique (h : MaxGoal n d) (u : MaxGoal n k) : d=k :=
  Nat.le_antisymm (max_i h u.1) (max_i u h.1)

theorem cubic (hn : 2≤n) :
    ∃ d, MaxGoal n d ∧ (∀ k, MaxGoal n k → k=d) ∧ n^3≤2^9*d ∧ d≤2^64*n^3 := by
  have hi := cubic_all hn
  obtain ⟨d,e|e⟩ := major_exists hi
  · exact ⟨d,e,fun k h => max_unique h e,lower hn e.1,max_i e hi⟩
  exfalso; apply e.2
  exact ⟨id,corner n,0,.stop (by simp [inside,corner]; omega)⟩

end SlideCore
#print axioms SlideCore.cubic_large
#print axioms SlideCore.cubic_all
#print axioms SlideCore.cubic
