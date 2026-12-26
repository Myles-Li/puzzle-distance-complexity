-- SPDX-License-Identifier: MIT
-- 五阶数字华容道的单步关系，以及实际步数与步数上限的对应。
import CoverDefs
import models.HalfTurn

namespace Coverage
open SlideCore

def tileEdge (x y : Board × Cell) : Prop :=
  inside 5 x.2 ∧ inside 5 y.2 ∧ dist x.2 y.2 = 1 ∧
    y.1 = swap x.2 y.2 x.1

theorem tileSym : Sym tileEdge := by
  intro x y e
  obtain ⟨hx, hy, adj, eq⟩ := e
  refine ⟨hy, hx, (dist_symm _ _).trans adj, ?_⟩
  rw [eq, swap_comm y.2 x.2, swap_twice]

-- 坐标是自然数。在上边界或左边界减一会得到原坐标，稍后按距离剔除。
private def targets (s : Cell) : List Cell :=
  [(s.1+1, s.2), (s.1-1, s.2), (s.1, s.2+1), (s.1, s.2-1)]

private theorem mem_targets (s t : Cell) (h : dist s t = 1) : t ∈ targets s := by
  rcases s with ⟨a, b⟩
  rcases t with ⟨i, j⟩
  simp [dist] at h
  simp [targets]
  omega

private def canSlide (s t : Cell) : Bool :=
  decide ((s.1 < 5 ∧ s.2 < 5) ∧ (t.1 < 5 ∧ t.2 < 5) ∧ dist s t = 1)

private theorem canSlide_spec (s t : Cell) :
    canSlide s t = true ↔ inside 5 s ∧ inside 5 t ∧ dist s t = 1 := by
  simp [canSlide, inside]

private theorem filter_size {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => cases h : p x <;> simp [List.filter, h] <;> omega

-- 先筛选空格的去向，再交换相邻两格。无须判断两个局面函数是否相等。
theorem tileDegree : Degree tileEdge 4 := by
  intro x
  let f : Cell → Board × Cell := fun t => (swap x.2 t x.1, t)
  refine ⟨((targets x.2).filter (canSlide x.2)).map f, ?_, ?_⟩
  · rw [List.length_map]
    exact filter_size _ _
  · intro y
    rw [List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨a, b, c⟩ := (canSlide_spec _ _).mp (List.mem_filter.mp ht).2
      exact ⟨a, b, c, rfl⟩
    · rintro ⟨hx, hy, adj, eq⟩
      exact ⟨y.2, List.mem_filter.mpr ⟨mem_targets _ _ adj,
        (canSlide_spec _ _).mpr ⟨hx, hy, adj⟩⟩, Prod.ext eq.symm rfl⟩

-- 图中的零步路径允许从任意点出发，实际移动要求空格起点也在界内。
theorem tileRoute {x y : Board × Cell} {t : Nat} (h : Path tileEdge x y t)
    (hx : inside 5 x.2) : Run 5 x.1 y.1 x.2 y.2 t := by
  induction h with
  | stop x => exact .stop hx
  | @step x y z k e _ ih =>
    obtain ⟨a, b, c, d⟩ := e
    apply Run.step a b c
    rw [← d]
    exact ih b

-- Run 可以提前停止。只计入真正发生的移动，所得路径长度不超过给定上限。
theorem tilePath {A B : Board} {s t : Cell} {m : Nat} (h : Run 5 A B s t m) :
    ∃ k, k ≤ m ∧ Path tileEdge (A, s) (B, t) k := by
  induction h with
  | stop _ => exact ⟨0, Nat.zero_le _, .stop _⟩
  | step hs hu adj _ ih =>
    obtain ⟨k, le, p⟩ := ih
    refine ⟨k+1, Nat.succ_le_succ le, .step ?_ p⟩
    exact ⟨hs, hu, adj, rfl⟩

theorem tileRun_iff {x y : Board × Cell} {t : Nat} :
    Run 5 x.1 y.1 x.2 y.2 t ↔ inside 5 x.2 ∧ ∃ k, k ≤ t ∧ Path tileEdge x y k := by
  exact ⟨fun h => ⟨h.src, tilePath h⟩, fun ⟨hx, _, le, p⟩ => (tileRoute p hx).weaken le⟩

end Coverage
