-- SPDX-License-Identifier: MIT
-- 五阶普通 Loopover 的一步关系、相邻局面表和真实移动序列。
import CoverDefs
import RectDiameter

namespace Coverage
open Rect Rect.P

-- 置换把目标格映到当前格。新动作左乘，每次只移动一行或一列一格。
def loopEdge (p q : Rect.Board 5 5) : Prop :=
  ∃ a : Rect.Board 5 5, Rect.Unit a ∧ q = a * p

theorem loopSym : Sym loopEdge := by
  rintro p q ⟨a, h, rfl⟩
  exact ⟨a.rev, h.rev, (rev_cancel_assoc a p).symm⟩

private def lines5 : List (Fin 5) := [0, 1, 2, 3, 4]

private theorem in_lines5 (i : Fin 5) : i ∈ lines5 := by
  simp [lines5]
  omega

private theorem block_mem {X : Type} {x : X} {l r : List X} :
    x ∈ l ++ r ↔ x ∈ l ∨ x ∈ r := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.cons_append, List.mem_cons, ih, or_assoc]

-- 按右、左、下、上的顺序列出四组单位移动，每组均有五项。
private def shifts5 : List (Rect.Board 5 5) :=
  let u := rot (n := 5) (by decide)
  lines5.map (fun i => R i u) ++
    (lines5.map (fun i => R i u.rev) ++
      (lines5.map (fun i => C i u) ++ lines5.map (fun i => C i u.rev)))

private theorem shift_mem (a : Rect.Board 5 5) : a ∈ shifts5 ↔ Rect.Unit a := by
  simp only [shifts5, block_mem, List.mem_map]
  constructor
  · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
    · exact .right i (by decide)
    · exact .left i (by decide)
    · exact .down i (by decide)
    · exact .up i (by decide)
  · intro h
    cases h with
    | right i _ => exact .inl ⟨i, in_lines5 i, rfl⟩
    | left i _ => exact .inr (.inl ⟨i, in_lines5 i, rfl⟩)
    | down i _ => exact .inr (.inr (.inl ⟨i, in_lines5 i, rfl⟩))
    | up i _ => exact .inr (.inr (.inr ⟨i, in_lines5 i, rfl⟩))

theorem loopDegree : Degree loopEdge 20 := by
  intro p
  refine ⟨shifts5.map (fun a => a * p), ?_, ?_⟩
  · rw [List.length_map]
    exact Nat.le_refl 20
  · intro q
    simp only [List.mem_map, shift_mem, loopEdge]
    constructor
    · rintro ⟨a, h, e⟩
      exact ⟨a, h, e.symm⟩
    · rintro ⟨a, h, e⟩
      exact ⟨a, h, e.symm⟩

variable {p q : Rect.Board 5 5} {k : Nat}

-- Steps 在末尾接一步。反向行走就能从最后一步开始逐步撤销。
private theorem undo_shifts (h : Steps k q) (p : Rect.Board 5 5) :
    Path loopEdge (q * p) p k := by
  induction h with
  | nil => exact .stop p
  | @snoc k b a _ ha ih =>
    exact .step ⟨a.rev, ha.rev, (rev_cancel_assoc a (b * p)).symm⟩ ih

-- 从任意起点到终点的路径，与实现其相对置换的移动序列逐步等长。
theorem loopPath : Path loopEdge p q k ↔ Rect.Steps k (q * p.rev) := by
  constructor
  · intro path
    induction path with
    | stop x => rw [cancel_rev]; exact .nil
    | @step x y z j e _ ih =>
      obtain ⟨a, ha, rfl⟩ := e
      have h := (Steps.unit ha).cat ih
      simpa only [rev_mul, assoc, rev_cancel, mul_one, Nat.add_comm 1 j] using h
  · intro h
    simpa only [rev_mul, rev_rev, assoc, rev_cancel, mul_one] using undo_shifts h.rev q

theorem loopSteps : Path loopEdge 1 q k ↔ Rect.Steps k q := by
  simpa only [rev_one, mul_one] using (loopPath (p := 1) (q := q) (k := k))

theorem loopSolve : Path loopEdge q 1 k ↔ Rect.Steps k q := by
  rw [loopPath, Rect.P.one_mul]
  exact ⟨fun h => h.rev, fun h => h.rev⟩

theorem loopReachable : Rect.Reachable q ↔ ∃ k, Path loopEdge 1 q k := by
  simp only [Rect.Reachable, loopSteps]

-- 覆盖半径按真实单位移动计。只用目标局面为中心时，正好回到全体上界。
theorem loopCovers (hubs : List (Rect.Board 5 5)) (r : Nat) :
    Covers Rect.Reachable loopEdge hubs r ↔
    ∀ q, Rect.Reachable q → ∃ p, p ∈ hubs ∧ Rect.Short r (q * p.rev) := by
  simp only [Covers, Short, loopPath]

theorem loopBounds (r : Nat) :
    Covers Rect.Reachable loopEdge [1] r ↔ Rect.Bounds 5 5 r := by
  simp [Covers, Rect.Bounds, Short, loopPath]

end Coverage

#print axioms Coverage.loopSym
#print axioms Coverage.loopDegree
#print axioms Coverage.loopPath
#print axioms Coverage.loopSteps
#print axioms Coverage.loopSolve
#print axioms Coverage.loopReachable
#print axioms Coverage.loopCovers
#print axioms Coverage.loopBounds
