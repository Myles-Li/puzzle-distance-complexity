-- SPDX-License-Identifier: MIT
-- 从任何曼哈顿余量的均值界得到指数尾。只对最短解使用邻近好盘，无须搜出最近盘。
import AvgRadius
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n M z k t D : Nat} {B : Nat → Board} {A : Board}

noncomputable def small (n D : Nat) (A : Board) :=
  accept n A*(if opt n A≤rawMD n A+D then 1 else 0)
noncomputable def large (n D : Nat) (A : Board) :=
  accept n A*(if rawMD n A+D<opt n A then 1 else 0)

theorem all_md (a : wins n A) : rawMD n A≤opt n A := by
  obtain ⟨p,best⟩ := opt_spec a
  rw [legal_md (p:=p) ⟨_,best.1⟩]
  exact md_lower best.1

theorem point_charge (n D : Nat) (A : Board) :
    (2*(D+1))*accept n A+accept n A*rawMD n A≤
    accept n A*opt n A+(2*(D+1))*small n (2*D+1) A := by
  by_cases h : wins n A
  · have lb := all_md h
    simp only [small,accept,if_pos h,Nat.one_mul,Nat.mul_one]
    split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega
  simp [small,accept,h]

theorem half_small (hn : 5≤n) (r : Roster (Regular n) M B)
    (avg : weighted n M B (opt n) ≤ weighted n M B (rawMD n)+readers n M B*D) :
    M≤4*tallyB M B (small n (2*D+1)) := by
  have h := total_mono M (fun i _ => point_charge n D (B i))
  simp only [total_add,total_mul] at h
  change 2*(D+1)*readers n M B+weighted n M B (rawMD n) ≤
    weighted n M B (opt n)+2*(D+1)*tallyB M B (small n (2*D+1)) at h
  have half0 : 2*readers n M B=M := half_all hn r
  rw [Nat.mul_comm _ D] at avg
  have q : readers n M B≤2*tallyB M B (small n (2*D+1)) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<D+1 by omega)
    rw [Nat.mul_left_comm (D+1) 2,Nat.succ_mul D,Nat.succ_mul D]
    rw [Nat.mul_assoc,Nat.mul_assoc 2 (D+1),
      Nat.succ_mul D,Nat.succ_mul D] at h
    omega
  omega

theorem median_tail {c : Nat} (hn : 5≤n) (r : Roster (Regular n) M B)
    (many : M≤c*tallyB M B (small n D))
    (p : 0<z) (room : n*n≤t*z^2) (k : Nat) :
    2^k*tallyB M B (large n (D+spare n (z*(2*t+k)))) ≤ c*M := by
  apply tail_bound (T:=0) r (radius_lip (G:=good n D) (good_exists hn D)) _ _ p room many
  · intro A a
    by_cases h : wins n A
    · by_cases y : opt n A≤rawMD n A+D
      · exact .inr ⟨by simp [small,accept,h,y],Nat.le_of_eq (radius_zero (G:=good n D) ⟨a,h,y⟩)⟩
      exact .inl (by simp [small,accept,h,y])
    exact .inl (by simp [small,accept,h])
  intro A a
  by_cases h : wins n A
  · by_cases y : rawMD n A+(D+spare n (z*(2*t+k)))<opt n A
    · refine .inr ⟨by simp [large,accept,h,y],?_⟩
      by_cases e : radius (good n D) A≤z*(2*t+k)
      · have := close_solved hn a h e
        omega
      omega
    exact .inl (by simp [large,accept,h,y])
  exact .inl (by simp [large,accept,h])

theorem average_tail (hn : 5≤n) (r : Roster (Regular n) M B)
    (avg : weighted n M B (opt n)≤weighted n M B (rawMD n)+readers n M B*D)
    (p : 0<z) (room : n*n≤t*z^2) (k : Nat) :
    2^k*weighted n M B (fun A =>
      if rawMD n A+(2*D+1+spare n (z*(2*t+k)))<opt n A then 1 else 0) ≤ 8*readers n M B := by
  have e := median_tail hn r (half_small hn r avg) p room k
  have h : 2*readers n M B=M := half_all hn r
  exact Nat.le_trans e (by omega)
end BoardSpread
#print axioms BoardSpread.median_tail
#print axioms BoardSpread.average_tail
