-- SPDX-License-Identifier: MIT
-- 最后一层没有新增局面，当且仅当 K 步已覆盖全部可解局面。
import SlideDiameter
import RectDiameter

namespace Coverage

-- 数字华容道的 Run 用步数上限计数。先缩短首步之后的移动序列，
-- 再接回首步，所得上限恰为 K+1，故可再用一次封闭条件。
theorem tilesClosed (n K : Nat) :
    SlideCore.Major n K ↔
      ∀ A a, SlideCore.Run n A id a (SlideCore.corner n) (K+1) →
        SlideCore.Run n A id a (SlideCore.corner n) K := by
  constructor
  · exact fun h A a r => h A a ⟨K+1,r⟩
  intro close A a sol
  obtain ⟨k,r⟩ := sol
  induction k generalizing A a with
  | zero => exact r.weaken (Nat.zero_le _)
  | succ k ih =>
    cases r with
    | stop inside => exact .stop inside
    | step ha hb adj tail =>
      exact close _ _ (.step ha hb adj (ih _ _ tail))

-- 普通 Loopover 的 Steps 记录实际长度，Short 才是步数上限。
-- 若缩短后的前缀不足 K 步，接回最后一步仍不超限，无须人为补步。
theorem rectClosed (m n K : Nat) :
    Rect.Bounds m n K ↔
      ∀ p : Rect.Board m n, Rect.Steps (K+1) p → Rect.Short K p := by
  constructor
  · exact fun h p r => h p ⟨K+1,r⟩
  intro close p sol
  obtain ⟨k,r⟩ := sol
  induction r with
  | nil => exact Rect.Short.empty K
  | snoc _ last ih =>
    obtain ⟨j,le,w⟩ := ih
    by_cases eq : j=K
    · subst j
      exact close _ (w.snoc last)
    exact ⟨j+1,by omega,w.snoc last⟩

theorem loopsClosed (n K : Nat) :
    Rect.Bounds n n K ↔
      ∀ p : Rect.Board n n, Rect.Steps (K+1) p → Rect.Short K p :=
  rectClosed n n K

-- 最坏距离恰为 K 还要求第 K 层非空。K=0 时不存在前一层，
-- 因此仍需一个可解局面，但无需否定零步解。
theorem tilesExact (n K : Nat) :
    SlideCore.MaxGoal n K ↔
      (∀ A a, SlideCore.Run n A id a (SlideCore.corner n) (K+1) →
        SlideCore.Run n A id a (SlideCore.corner n) K) ∧
      ∃ A a, SlideCore.Run n A id a (SlideCore.corner n) K ∧
        (0<K → ¬SlideCore.Run n A id a (SlideCore.corner n) (K-1)) := by
  constructor
  · rintro ⟨bound,A,a,r,least⟩
    refine ⟨(tilesClosed n K).mp bound,A,a,r,?_⟩
    intro pos shorter
    have := least _ shorter
    omega
  rintro ⟨close,A,a,r,prev⟩
  refine ⟨(tilesClosed n K).mpr close,A,a,r,?_⟩
  intro j w
  exact Nat.le_of_not_lt fun lt => prev (by omega) (w.weaken (by omega))

theorem rectExact (m n K : Nat) :
    Rect.Diameter m n K ↔
      (∀ p : Rect.Board m n, Rect.Steps (K+1) p → Rect.Short K p) ∧
      ∃ p : Rect.Board m n, Rect.Steps K p ∧ (0<K → ¬Rect.Short (K-1) p) := by
  constructor
  · rintro ⟨bound,p,r,least⟩
    refine ⟨(rectClosed m n K).mp bound,p,r,?_⟩
    rintro pos ⟨j,le,w⟩
    have := least j w
    omega
  rintro ⟨close,p,r,prev⟩
  refine ⟨(rectClosed m n K).mpr close,p,r,?_⟩
  intro j w
  exact Nat.le_of_not_lt fun lt => prev (by omega) ⟨j,by omega,w⟩

theorem loopsExact (n K : Nat) :
    Rect.Diameter n n K ↔
      (∀ p : Rect.Board n n, Rect.Steps (K+1) p → Rect.Short K p) ∧
      ∃ p : Rect.Board n n, Rect.Steps K p ∧ (0<K → ¬Rect.Short (K-1) p) :=
  rectExact n n K

-- 即使事先不知道最大值，否定上界 K 也等价于存在恰需 K+1 步的局面。
theorem tilesBeyond (n K : Nat) :
    ¬SlideCore.Major n K ↔ ∃ A a, SlideCore.Finishing.Best n A a (K+1) := by
  constructor
  · intro fail
    apply Classical.byContradiction
    intro none
    apply fail
    apply (tilesClosed n K).mpr
    intro A a r
    apply Classical.byContradiction
    intro no
    apply none
    refine ⟨A,a,r,?_⟩
    intro j w
    exact Nat.lt_of_not_ge fun le => no (w.weaken le)
  rintro ⟨A,a,r,least⟩ bound
  have := least K ((tilesClosed n K).mp bound A a r)
  omega

theorem rectBeyond (m n K : Nat) :
    ¬Rect.Bounds m n K ↔
      ∃ p : Rect.Board m n, Rect.Steps (K+1) p ∧ ∀ j, Rect.Steps j p → K+1≤j := by
  constructor
  · intro fail
    apply Classical.byContradiction
    intro none
    apply fail
    apply (rectClosed m n K).mpr
    intro p r
    apply Classical.byContradiction
    intro no
    apply none
    refine ⟨p,r,?_⟩
    intro j w
    exact Nat.lt_of_not_ge fun le => no ⟨j,le,w⟩
  rintro ⟨p,r,least⟩ bound
  obtain ⟨j,le,w⟩ := (rectClosed m n K).mp bound p r
  have := least j w
  omega

theorem loopsBeyond (n K : Nat) :
    ¬Rect.Bounds n n K ↔
      ∃ p : Rect.Board n n, Rect.Steps (K+1) p ∧ ∀ j, Rect.Steps j p → K+1≤j :=
  rectBeyond n n K

end Coverage

#print axioms Coverage.tilesClosed
#print axioms Coverage.rectClosed
#print axioms Coverage.loopsClosed
#print axioms Coverage.tilesBeyond
#print axioms Coverage.rectBeyond
#print axioms Coverage.loopsBeyond
#print axioms Coverage.tilesExact
#print axioms Coverage.rectExact
#print axioms Coverage.loopsExact
