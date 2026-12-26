-- SPDX-License-Identifier: MIT
import RunMark

/-!
不依赖交口树存在性的普遍可解性。任意若干个互不重叠的方块，
只要没有覆盖空格，就可以一块一块地实现三循环。费用界同样是显式的。
-/
namespace Physical.Sync
open TileCharge Grid PuzzleLogic Upper
variable {n : Nat} {β : Pos n} {ms : List Mark} {d : RootPlan} {A : Board n}

theorem separate_loops (large : 5 ≤ n) (uniq : Unique (coverList ms))
    (fit : ∀ t, t ∈ ms → ∀ x, x ∈ t.labels → On n x) (free : emb β ∉ coverList ms) :
    SlideCore.Run n (extend (board β ms)) id
      (point β) (point β) (1408*(n+n)*ms.length) := by
  induction ms with
  | nil =>
    have eq : board β [] = id := funext (fun p => bare [] β p (by simp [coverList]))
    rw [eq,extend_id]
    exact .stop (inside _)
  | cons m ms ih =>
    have away : emb β ∉ m.labels :=
      fun hit => free ((concat_member _ _ _).mpr (.inl hit))
    have spare : emb β ∉ coverList ms :=
      fun hit => free ((concat_member _ _ _).mpr (.inr hit))
    have main := one_loop large uniq (fit m (by simp)) away
    have tail := ih (peel _ _ uniq).2 (fun t ht => fit t (by simp [ht])) spare
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact main.reverse.trans tail

theorem solve_marks (large : 5 ≤ n) (uniq : Unique (coverList ms))
    (fit : ∀ t, t ∈ ms → ∀ x, x ∈ t.labels → On n x) (free : emb β ∉ coverList ms) :
    ∃ qs, Walk β (board β ms) β qs id β ∧ qs.length ≤ 1408*(n+n)*ms.length := by
  have h := separate_loops large uniq fit free
  rw [← extend_id n] at h
  exact recover h (bare _ _ _ free)

#print axioms solve_marks

theorem within_board (st : RootStatic d β A) :
    ∀ m, m ∈ d.marks → ∀ x, x ∈ m.labels → On n x := by
  intro m hm x hx
  obtain ⟨a,b,c,g⟩ := squareSites (st.square m hm)
  simp only [Mark.labels,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

theorem realizes (st : RootStatic d β A) (cover : ∀ x, d.tube x ≠ none →
    ∃ m, m ∈ d.marks ∧ x ∈ m.labels) : A = board β d.marks := by
  funext p
  by_cases hit : emb p ∈ coverList d.marks
  · obtain ⟨m,hm,inside⟩ := cover_parts _ _ hit
    exact fixedSquare (st.square _ hm) (board_square β st.unique hm (within_board st _ hm)) inside
  have empty : d.tube (emb p) = none := by
    cases e : d.tube (emb p) with
    | none => rfl
    | some j =>
      obtain ⟨m,hm,in_m⟩ := cover _ (by rw [e]; simp)
      exact False.elim (hit (in_table hm in_m))
  rw [st.fixed p empty,bare _ _ _ hit]

theorem solvable (large : 5 ≤ n) (st : RootStatic d β A)
    (cover : ∀ x, d.tube x ≠ none → ∃ m, m ∈ d.marks ∧ x ∈ m.labels) :
    ∃ qs, Walk β A β qs id β ∧ qs.length ≤ 1408*(n+n)*d.marks.length := by
  rw [realizes st cover]
  refine solve_marks large st.unique (within_board st) ?_
  intro hit
  obtain ⟨m,hm,ins⟩ := cover_parts _ _ hit
  rw [st.home] at ins
  exact st.covered m hm _ ins st.free

#print axioms realizes
#print axioms solvable

end Physical.Sync
