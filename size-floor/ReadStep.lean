-- SPDX-License-Identifier: MIT
-- 空格与相邻数字块交换后，两种读序中恰有一种可能改变。
import Readings

namespace SizeFloor
open SlideCore
open PatternSearch (Jump Step PairRead)

-- 读序下标还原到格子再编号，得到原下标。反方向需要格子在方格内。
private theorem index_cell (n : Nat) (c : Bool) (i : Nat) :
    code n c (cellAt n c i) = i := by
  have h := Nat.div_add_mod i n
  rw [Nat.mul_comm n (i / n)] at h
  cases c <;> exact h

private theorem cell_index {n : Nat} (c : Bool) {p : Cell} (hp : inside n p) :
    cellAt n c (code n c p) = p := by
  have h : 0 < n := Nat.zero_lt_of_lt hp.1
  cases c with
  | false =>
    change ((p.1*n + p.2)/n, (p.1*n + p.2)%n) = p
    rw [Nat.mul_comm p.1 n, Nat.mul_add_div h, Nat.div_eq_of_lt hp.2,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2]
  | true =>
    change ((p.2*n + p.1)%n, (p.2*n + p.1)/n) = p
    rw [Nat.mul_comm p.2 n, Nat.mul_add_div h, Nat.div_eq_of_lt hp.1,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.1]

private theorem index_bound {n : Nat} (c : Bool) {p : Cell} (hp : inside n p) :
    code n c p < n*n := by
  have bound {a b : Nat} (ha : a < n) (hb : b < n) : a*n + b < n*n := by
    have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ha)
    rw [Nat.succ_mul] at h
    omega
  cases c
  · exact bound hp.1 hp.2
  · exact bound hp.2 hp.1

private theorem segment_length (f : Nat → Nat) (i m : Nat) :
    (seqFrom f i m).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => rw [seqFrom, List.length_cons, ih]

private theorem segment_split (f : Nat → Nat) (i a b : Nat) :
    seqFrom f i (a+b) = seqFrom f i a ++ seqFrom f (i+a) b := by
  induction a generalizing i with
  | zero => simp [seqFrom]
  | succ a ih =>
    rw [Nat.succ_add, seqFrom, seqFrom, ih, List.cons_append]
    rw [show i+1+a=i+a.succ by omega]

private theorem segment_same {f g : Nat → Nat} {i m : Nat}
    (agree : ∀ k, i ≤ k → k < i+m → f k = g k) :
    seqFrom f i m = seqFrom g i m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [seqFrom, seqFrom, agree i (by omega) (by omega),
      ih (i := i+1) (by intro k lo hi; apply agree <;> omega)]

-- 旧空格在 i，新空格在 j，且 i < j。跳过各自的空格后，前缀和后缀不变，
-- 原来在 j 的数字块从中间一段的末尾移到其开头。
private theorem skip_segment {N i j : Nat} {f g : Nat → Nat}
    (lt : i < j) (endlt : j < N) (moved : g i = f j)
    (same : ∀ k, k ≠ i → k ≠ j → g k = f k) :
    ∃ (v : Nat) (pre block tail : List Nat),
      block.length = j-i-1 ∧
      dropBlank N i f = pre ++ (block ++ (v :: tail)) ∧
      dropBlank N j g = pre ++ (v :: (block ++ tail)) := by
  let b := j-i-1
  let t := N-1-j
  have newpre : seqFrom g 0 i = seqFrom f 0 i := by
    apply segment_same
    intro k _ hi
    apply same <;> omega
  have newmid : seqFrom g (i+1) b = seqFrom f (i+1) b := by
    apply segment_same
    intro k lo hi
    apply same <;> omega
  have newtail : seqFrom g (j+1) t = seqFrom f (j+1) t := by
    apply segment_same
    intro k lo _
    apply same <;> omega
  refine ⟨f j, seqFrom f 0 i, seqFrom f (i+1) b, seqFrom f (j+1) t,
    segment_length _ _ _, ?_, ?_⟩
  · unfold dropBlank
    rw [show N-1-i=b+(t+1) by omega, segment_split,
      show i+1+b=j by omega, seqFrom]
  · have part : seqFrom g 0 j = seqFrom g 0 i ++ (g i :: seqFrom g (i+1) b) := by
      have h := segment_split g 0 i (b+1)
      rw [show i+(b+1)=j by omega, Nat.zero_add, seqFrom] at h
      exact h
    unfold dropBlank
    rw [part, newpre, moved, newmid, newtail, List.append_assoc, List.cons_append]

private theorem forward_reads {n : Nat} {s u : Cell} (A : Board)
    (hs : inside n s) (hu : inside n u) (c : Bool)
    (lt : code n c s < code n c u) :
    ∃ (v : Nat) (pre block tail : List Nat),
      block.length = code n c u - code n c s - 1 ∧
      reading n c A s = pre ++ (block ++ (v :: tail)) ∧
      reading n c (swap s u A) u = pre ++ (v :: (block ++ tail)) := by
  apply skip_segment lt (index_bound c hu)
  · unfold labels swap
    rw [cell_index c hs, cell_index c hu]
    simp [exchange]
  · intro k i j
    have left : cellAt n c k ≠ s := by
      intro eq
      exact i ((index_cell n c k).symm.trans (congrArg (code n c) eq))
    have right : cellAt n c k ≠ u := by
      intro eq
      exact j ((index_cell n c k).symm.trans (congrArg (code n c) eq))
    simp [labels, swap, exchange, left, right]

-- 间隔一格的读序中，删去空格后列表不变。间隔 n 格的读序中，
-- 数字块恰好越过 n-1 项。两者使用同一次真实交换。
private theorem change_axes {n : Nat} {s u : Cell} (A : Board)
    (hs : inside n s) (hu : inside n u) (c d : Bool)
    (far : code n c u = code n c s + n)
    (near : code n d u = code n d s + 1) :
    Jump (n-1) (reading n c A s) (reading n c (swap s u A) u) ∧
    reading n d A s = reading n d (swap s u A) u := by
  have h := hs.1
  constructor
  · obtain ⟨v, p, b, t, len, x, y⟩ := forward_reads A hs hu c (by omega)
    rw [x, y]
    exact .right v p b t (by omega)
  · obtain ⟨v, p, b, t, len, x, y⟩ := forward_reads A hs hu d (by omega)
    rw [x, y]
    cases b with
    | nil => rfl
    | cons z zs => rw [List.length_cons] at len; omega

-- 空格向下或向右移时，两种下标均增加。
private theorem increasing_step {n : Nat} {s u : Cell} (A : Board)
    (hs : inside n s) (hu : inside n u)
    (dir : (u.1 = s.1+1 ∧ u.2 = s.2) ∨ (u.1 = s.1 ∧ u.2 = s.2+1)) :
    Step (n-1) (readings n A s) (readings n (swap s u A) u) := by
  unfold readings
  rcases dir with ⟨dx, dy⟩ | ⟨dx, dy⟩
  · have h := change_axes A hs hu false true
      (by simp [code, dx, dy, Nat.succ_mul]; omega)
      (by simp [code, dx, dy, Nat.add_assoc])
    rw [h.2]
    exact .row h.1
  · have h := change_axes A hs hu true false
      (by simp [code, dx, dy, Nat.succ_mul]; omega)
      (by simp [code, dx, dy, Nat.add_assoc])
    rw [h.2]
    exact .col h.1

private theorem reverse_jump {k : Nat} {a b : List Nat} (h : Jump k a b) :
    Jump k b a := by
  cases h with
  | left v p x t len => exact .right v p x t len
  | right v p x t len => exact .left v p x t len

private theorem reverse_step {k : Nat} {a b : PairRead} (h : Step k a b) :
    Step k b a := by
  cases h with
  | row j => exact .row (reverse_jump j)
  | col j => exact .col (reverse_jump j)

-- 不要求局面中的标签互异，也不要求额外的空格标签假设。
theorem readStep {n : Nat} {s u : SlideCore.Cell} (A : SlideCore.Board)
    (hs : SlideCore.inside n s) (hu : SlideCore.inside n u)
    (adj : SlideCore.dist s u = 1) :
    PatternSearch.Step (n-1) (readings n A s) (readings n (SlideCore.swap s u A) u) := by
  unfold dist at adj
  by_cases forward : (u.1 = s.1+1 ∧ u.2 = s.2) ∨ (u.1 = s.1 ∧ u.2 = s.2+1)
  · exact increasing_step A hs hu forward
  have back := increasing_step (swap s u A) hu hs (by omega)
  rw [swap_comm u s, swap_twice] at back
  exact reverse_step back

#print axioms readStep

-- 保留引起读序变化的实际移动方向。空格上下移动时列号不变，
-- 只有按行读取时数字块才会跨过其他项。左右移动的情形正好相反。
theorem axisStep {n : Nat} {s u : Cell} (A : Board)
    (hs : inside n s) (hu : inside n u) (adj : dist s u = 1) :
    (Jump (n-1) (reading n false A s) (reading n false (swap s u A) u) ∧
      reading n true A s = reading n true (swap s u A) u ∧
      (u.1 = s.1 + 1 ∨ s.1 = u.1 + 1) ∧ s.2 = u.2) ∨
    (Jump (n-1) (reading n true A s) (reading n true (swap s u A) u) ∧
      reading n false A s = reading n false (swap s u A) u ∧
      (u.2 = s.2 + 1 ∨ s.2 = u.2 + 1) ∧ s.1 = u.1) := by
  unfold dist at adj
  have dirs : (u.1 = s.1 + 1 ∧ s.2 = u.2) ∨ (s.1 = u.1 + 1 ∧ s.2 = u.2) ∨
      (u.2 = s.2 + 1 ∧ s.1 = u.1) ∨ (s.2 = u.2 + 1 ∧ s.1 = u.1) := by omega
  rcases dirs with ⟨dx, dy⟩ | ⟨dx, dy⟩ | ⟨dy, dx⟩ | ⟨dy, dx⟩
  · have h := change_axes A hs hu false true
      (by simp [code, dx, dy, Nat.succ_mul]; omega)
      (by simp [code, dx, dy, Nat.add_assoc])
    exact .inl ⟨h.1, h.2, .inl dx, dy⟩
  · -- 向上时交换前后两个局面，逆向应用向下移动的结论。
    have h := change_axes (swap s u A) hu hs false true
      (by simp [code, dx, dy, Nat.succ_mul]; omega)
      (by simp [code, dx, dy, Nat.add_assoc])
    rw [swap_comm u s, swap_twice] at h
    exact .inl ⟨reverse_jump h.1, h.2.symm, .inr dx, dy⟩
  · have h := change_axes A hs hu true false
      (by simp [code, dx, dy, Nat.succ_mul]; omega)
      (by simp [code, dx, dy, Nat.add_assoc])
    exact .inr ⟨h.1, h.2, .inl dy, dx⟩
  · -- 向左时同样利用交换两次恢复原局面。
    have h := change_axes (swap s u A) hu hs true false
      (by simp [code, dx, dy, Nat.succ_mul]; omega)
      (by simp [code, dx, dy, Nat.add_assoc])
    rw [swap_comm u s, swap_twice] at h
    exact .inr ⟨reverse_jump h.1, h.2.symm, .inr dy, dx⟩

#print axioms axisStep
end SizeFloor
