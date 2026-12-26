-- SPDX-License-Identifier: MIT
-- 对任意集合证明覆盖下界，不要求集合有限，也不要求能判定局面相等。
import CoverCases
import CoverFresh

namespace Coverage

-- 已给定 N 个待覆盖的编号。逐个选取命中的集合成员，若已选过便沿用。
-- 排中律只用在“本次选中的局面是否已经出现”，不需要比较局面的算法。
private theorem finiteHits {X : Type} (H : X → Prop) (R : Nat → X → Prop)
    (N : Nat) (hit : ∀ i, i < N → ∃ y, H y ∧ R i y) :
    ∃ ys : List X, (∀ y, y ∈ ys → H y) ∧ Fresh ys ∧
      ∀ i, i < N → ∃ y, y ∈ ys ∧ R i y := by
  induction N with
  | zero =>
    exact ⟨[], fun y hy => False.elim (List.not_mem_nil y hy),
      True.intro, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    obtain ⟨ys, good, fresh, covered⟩ := ih (fun i hi => hit i (Nat.lt_succ_of_lt hi))
    obtain ⟨y, hy, ry⟩ := hit n (Nat.lt_succ_self n)
    have add : ∃ zs : List X, (∀ z, z ∈ zs → H z) ∧ Fresh zs ∧
        y ∈ zs ∧ ∀ z, z ∈ ys → z ∈ zs := by
      rcases Classical.em (y ∈ ys) with old | new
      · exact ⟨ys, good, fresh, old, fun _ h => h⟩
      · refine ⟨y :: ys, ?_, ⟨new, fresh⟩, List.mem_cons_self y ys,
          fun _ h => List.mem_cons_of_mem y h⟩
        intro z hz
        rcases List.mem_cons.mp hz with eq | mem
        · exact eq.symm ▸ hy
        · exact good z mem
    obtain ⟨zs, inH, unique, member, keep⟩ := add
    refine ⟨zs, inH, unique, ?_⟩
    intro i hi
    by_cases e : i = n
    · exact ⟨y, member, e.symm ▸ ry⟩
    · obtain ⟨z, mem, rz⟩ := covered i (by omega)
      exact ⟨z, keep z mem, rz⟩

-- 只对已知互异的 N 个局面提取有限子集，再对这 N 个局面应用覆盖计数。
-- 其余局面可能还要用集合中别的成员，无需假设整个集合能列成一张表。
theorem packSet {X : Type} {ok H : X → Prop} {e : X → X → Prop} {N r b : Nat}
    (many : Many ok N) (symm : Sym e)
    (hit : ∀ x, ok x → ∃ y, H y ∧ ∃ k, k ≤ r ∧ Path e x y k)
    (size : ∀ x : X, ∃ l : List X, l.length ≤ b ∧
      ∀ y k, k ≤ r → Path e x y k → y ∈ l) :
    ∃ ys : List X, (∀ y, y ∈ ys → H y) ∧ Fresh ys ∧ N ≤ ys.length * b := by
  obtain ⟨f, good, inj⟩ := many
  obtain ⟨ys, inH, fresh, chosen⟩ :=
    finiteHits H (fun i y => ∃ k, k ≤ r ∧ Path e (f i) y k) N
      (fun i hi => hit (f i) (good i hi))
  let image := fun x => ∃ i, i < N ∧ f i = x
  have distinct : Many image N := ⟨f, fun i hi => ⟨i, hi, rfl⟩, inj⟩
  have cover : Covers image e ys r := by
    apply (orient symm).mpr
    rintro x ⟨i, hi, rfl⟩
    exact chosen i hi
  exact ⟨ys, inH, fresh, packAt distinct cover size⟩

-- 数字华容道。每个局面可自行选择二十步内能够到达的集合成员。
theorem tilesSet {H : SlideCore.Board × SlideCore.Cell → Prop}
    (hit : ∀ A a, SlideCore.Solvable 5 A a →
      ∃ y, H y ∧ SlideCore.Run 5 A y.1 a y.2 20) :
    ∃ ys : List (SlideCore.Board × SlideCore.Cell),
      (∀ y, y ∈ ys → H y) ∧ Fresh ys ∧ 70418441877266164 ≤ ys.length := by
  have h := packSet (H := H) tileMany tileSym (by
    rintro ⟨A, a⟩ s
    obtain ⟨y, hy, run⟩ := hit A a s
    exact ⟨y, hy, tilePath run⟩) tileBall
  obtain ⟨ys, inH, fresh, bound⟩ := h
  refine ⟨ys, inH, fresh, ?_⟩
  rw [show count 25 = 7755605021665492992000000 by decide] at bound
  omega

-- 普通 Loopover。每一步循环移动一格，使用十步内的精细覆盖上界。
theorem loopsSet {H : Rect.Board 5 5 → Prop}
    (hit : ∀ x : Rect.Board 5 5, Rect.Reachable x →
      ∃ y, H y ∧ Rect.Short 10 (y * x.rev)) :
    ∃ ys : List (Rect.Board 5 5),
      (∀ y, y ∈ ys → H y) ∧ Fresh ys ∧ 13110813825076 ≤ ys.length := by
  have h := packSet (H := H) loopMany loopSym (by
    intro x s
    obtain ⟨y, hy, k, le, walk⟩ := hit x s
    exact ⟨y, hy, k, le, loopPath.mpr walk⟩) shiftBall
  obtain ⟨ys, inH, fresh, bound⟩ := h
  refine ⟨ys, inH, fresh, ?_⟩
  rw [show count 25 = 7755605021665492992000000 by decide] at bound
  omega

#print axioms packSet
#print axioms tilesSet
#print axioms loopsSet
end Coverage
