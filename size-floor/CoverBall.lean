-- SPDX-License-Identifier: MIT
-- 有界度无向图中的球。只在第一层保留所有邻居，此后每层少算来路。
import CoverDefs

namespace Coverage
section
variable {X : Type} {e : X → X → Prop} {d : Nat}

-- 删去指定元素的一次出现。不要求邻居表无重复，也不需要判等算法。
private theorem dropOne {p : X} {xs : List X} (h : p ∈ xs) :
    ∃ ys : List X, ys.length + 1 = xs.length ∧
      (∀ y, y ∈ ys → y ∈ xs) ∧ (∀ y, y ∈ xs → y ≠ p → y ∈ ys) := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil p h)
  | cons x xs ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst x
      refine ⟨xs, rfl, fun y hy => List.mem_cons.mpr (.inr hy), ?_⟩
      intro y hy ne
      exact (List.mem_cons.mp hy).resolve_left ne
    · obtain ⟨ys, len, sub, keep⟩ := ih ht
      refine ⟨x :: ys, ?_, ?_, ?_⟩
      · rw [List.length_cons, List.length_cons, ← len]
      · intro y hy
        exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (sub y))
      · intro y hy ne
        exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (fun hy => keep y hy ne))

-- 若从 p 起步，经 x 再走 k 步是一条最短路，则表 l 覆盖终点。
private def Below (e : X → X → Prop) (p x : X) (r : Nat) (l : List X) : Prop :=
  ∀ z k, k ≤ r → Path e x z k → (∀ t, t < k+1 → ¬Path e p z t) → z ∈ l

-- 汇集每个邻居的覆盖表。不同路线即使重合也可分开计入长度。
private theorem collect {p : X} {r b : Nat} (xs : List X)
    (ok : ∀ x, x ∈ xs → e p x)
    (ih : ∀ x, e p x → ∃ l : List X, l.length ≤ b ∧ Below e p x r l) :
    ∃ l : List X, l.length ≤ xs.length*b ∧ ∀ x, x ∈ xs → Below e p x r l := by
  induction xs with
  | nil =>
    exact ⟨[], Nat.zero_le _, fun x hx => False.elim (List.not_mem_nil x hx)⟩
  | cons x xs rest =>
    obtain ⟨u, hu, head⟩ := ih x (ok x (List.mem_cons.mpr (.inl rfl)))
    obtain ⟨v, hv, tail⟩ := rest (fun y hy => ok y (List.mem_cons.mpr (.inr hy)))
    refine ⟨v ++ u, ?_, ?_⟩
    · rw [List.length_append, List.length_cons, Nat.succ_mul]
      exact Nat.add_le_add hv hu
    · intro y hy z k hk path short
      rcases List.mem_cons.mp hy with he | ht
      · subst y
        exact List.mem_append_of_mem_right v (head z k hk path short)
      · exact List.mem_append_of_mem_left u (tail y ht z k hk path short)

private theorem branchList (symm : Sym e) (deg : Degree e d) (r : Nat) :
    ∀ p x, e p x → ∃ l : List X, l.length ≤ branch d r ∧ Below e p x r l := by
  induction r with
  | zero =>
    intro p x _
    refine ⟨[x], Nat.le_refl 1, ?_⟩
    intro z k hk path _
    have hz : k = 0 := by omega
    subst k
    cases path
    exact List.mem_cons.mpr (.inl rfl)
  | succ r ih =>
    intro p x edge
    obtain ⟨xs, size, adj⟩ := deg x
    obtain ⟨ys, len, sub, keep⟩ := dropOne ((adj p).mpr (symm p x edge))
    have bound : ys.length ≤ d-1 := by omega
    obtain ⟨l, hl, cover⟩ :=
      collect ys (fun y hy => (adj y).mp (sub y hy)) (ih x)
    refine ⟨x :: l, ?_, ?_⟩
    · rw [List.length_cons, branch, Nat.add_comm 1]
      exact Nat.succ_le_succ (Nat.le_trans hl (Nat.mul_le_mul_right _ bound))
    · intro z k hk path short
      cases path with
      | stop => exact List.mem_cons.mpr (.inl rfl)
      | @step _ y _ t next tail =>
        -- 若 y 就是来处 p，去掉这两步便得到一条更短的路。
        have ne : y ≠ p := by
          intro eq
          subst y
          exact short t (by omega) tail
        apply List.mem_cons.mpr
        apply Or.inr
        apply cover y (keep y ((adj y).mpr next) ne) z t (by omega) tail
        -- 最短路径的后缀也是最短路径。
        intro j hj shorter
        exact short (j+1) (by omega) (.step edge shorter)

end

theorem ball {X : Type} {e : X → X → Prop} {d : Nat} (symm : Sym e)
    (deg : Degree e d) (x : X) (r : Nat) :
    ∃ l : List X, l.length ≤ cap d r ∧ ∀ y k, k ≤ r → Path e x y k → y ∈ l := by
  cases r with
  | zero =>
    refine ⟨[x], Nat.le_refl 1, ?_⟩
    intro y k hk path
    have hz : k = 0 := by omega
    subst k
    cases path
    exact List.mem_cons.mpr (.inl rfl)
  | succ r =>
    obtain ⟨xs, size, adj⟩ := deg x
    obtain ⟨l, hl, cover⟩ := collect xs (fun y hy => (adj y).mp hy)
      (branchList symm deg r x)
    refine ⟨x :: l, ?_, ?_⟩
    · change l.length.succ ≤ 1 + d * branch d r
      rw [Nat.add_comm 1]
      exact Nat.succ_le_succ (Nat.le_trans hl (Nat.mul_le_mul_right _ size))
    · intro y k
      -- 只要还能缩短，就用强归纳处理更短的路径。
      induction k using Nat.strongInductionOn with
      | ind k ih =>
        intro hk path
        by_cases shorter : ∃ t, t < k ∧ Path e x y t
        · obtain ⟨t, ht, alt⟩ := shorter
          exact ih t ht (by omega) alt
        · cases path with
          | stop => exact List.mem_cons.mpr (.inl rfl)
          | @step _ u _ t edge tail =>
            exact List.mem_cons.mpr (.inr (cover u ((adj u).mpr edge) _ t
              (by omega) tail (fun j hj alt => shorter ⟨j, hj, alt⟩)))

#print axioms ball
end Coverage
