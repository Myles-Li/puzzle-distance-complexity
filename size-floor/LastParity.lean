-- SPDX-License-Identifier: MIT
-- 数字华容道的最后一层。相同起点和终点之间的实际步数具有相同的奇偶性。
import LastLayer

namespace Coverage
open SlideCore SlideCore.Lane

-- 原有 Run 表示至多移动 k 步。此处只有零步时允许停止，
-- 每个 step 仍沿用同一合法性判定、空格位置和数字块交换规则。
inductive ExactRun (n : Nat) : Board → Board → Cell → Cell → Nat → Prop where
  | stop {A : Board} {s : Cell} (hs : inside n s) : ExactRun n A A s s 0
  | step {A B : Board} {s u t : Cell} {k : Nat}
      (hs : inside n s) (hu : inside n u) (adj : dist s u = 1)
      (tail : ExactRun n (swap s u A) B u t k) : ExactRun n A B s t (k+1)

variable {n k j : Nat} {A B : Board} {s t : Cell}

theorem ExactRun.bound (r : ExactRun n A B s t k) : Run n A B s t k := by
  induction r with
  | stop hs => exact .stop hs
  | step hs hu adj _ ih => exact .step hs hu adj ih

theorem run_iff_exact :
    Run n A B s t k ↔ ∃ j, j ≤ k ∧ ExactRun n A B s t j := by
  constructor
  · intro r
    induction r with
    | stop hs => exact ⟨0,Nat.zero_le _,.stop hs⟩
    | step hs hu adj _ ih =>
      obtain ⟨j,le,w⟩ := ih
      exact ⟨j+1,Nat.succ_le_succ le,.step hs hu adj w⟩
  rintro ⟨_,le,w⟩
  exact w.bound.weaken le

-- 空格每移动一格，行号与列号之和的奇偶性就翻转一次。
theorem ExactRun.parity (r : ExactRun n A B s t k) :
    k%2 = (color s + color t)%2 := by
  induction r with
  | stop _ => omega
  | @step _ _ s u _ _ _ _ adj _ ih =>
    have cs := color_lt s
    have cu := color_lt u
    have flip : color s ≠ color u := by
      intro e
      have bad := (same_iff s u).mpr e
      simp [sameColor,adj] at bad
    omega

theorem ExactRun.sameParity (r : ExactRun n A B s t k) (w : ExactRun n A B s t j) :
    k%2 = j%2 := r.parity.trans w.parity.symm

-- 若一条 k+1 步的真实路径能缩短，至少可以省下两步。
theorem ExactRun.cut (r : ExactRun n A B s t (k+1)) (shorter : Run n A B s t k) :
    Run n A B s t (k-1) := by
  obtain ⟨j,le,w⟩ := run_iff_exact.mp shorter
  have same := r.sameParity w
  exact w.bound.weaken (by omega)

-- 从标准目标出发。反向蕴含中，原路径若没有用满 K+1 步，
-- 则已经满足 K 步的上限。只有确实走满时才调用缩短条件。
theorem tilesOddCut (n K : Nat) (pos : 0<K) :
    SlideCore.Major n K ↔
      ∀ A a, ExactRun n id A (corner n) a (K+1) →
        Run n id A (corner n) a (K-1) := by
  constructor
  · intro h A a r
    exact r.cut (h A a ⟨K+1,r.bound.reverse⟩).reverse
  intro cut
  apply (tilesClosed n K).mpr
  intro A a r
  obtain ⟨j,le,w⟩ := run_iff_exact.mp r.reverse
  by_cases full : j=K+1
  · subst j
    exact (cut A a w).reverse.weaken (by omega)
  exact w.bound.reverse.weaken (by omega)

-- 还可把“至多 K−1 步”换成“恰好 K−1 步”。原路径首步给出
-- 可用的相邻格，沿这条边往返可补足任意偶数步，不改变任何数字块。
theorem ExactRun.pad {u : Cell} (w : ExactRun n A B s t j)
    (hs : inside n s) (hu : inside n u) (adj : dist s u = 1) (d : Nat) :
    ExactRun n A B s t (j+2*d) := by
  induction d with
  | zero => simpa using w
  | succ d ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    refine .step hs hu adj (.step hu hs ((dist_symm u s).trans adj) ?_)
    rw [swap_comm u s,swap_twice]
    exact ih

theorem ExactRun.exactCut (r : ExactRun n A B s t (k+1)) (pos : 0<k)
    (shorter : Run n A B s t (k-1)) : ExactRun n A B s t (k-1) := by
  obtain ⟨j,le,w⟩ := run_iff_exact.mp shorter
  have same := r.sameParity w
  have len : j+2*((k-1-j)/2)=k-1 := by omega
  cases r with
  | step hs hu adj _ =>
    have e := w.pad hs hu adj ((k-1-j)/2)
    rw [len] at e
    exact e

theorem tilesOddCutExact (n K : Nat) (pos : 0<K) :
    SlideCore.Major n K ↔
      ∀ A a, ExactRun n id A (corner n) a (K+1) →
        ExactRun n id A (corner n) a (K-1) := by
  rw [tilesOddCut n K pos]
  exact ⟨fun h A a r => r.exactCut pos (h A a r),fun h A a r => (h A a r).bound⟩

end Coverage

#print axioms Coverage.run_iff_exact
#print axioms Coverage.ExactRun.parity
#print axioms Coverage.ExactRun.cut
#print axioms Coverage.tilesOddCut
#print axioms Coverage.tilesOddCutExact
