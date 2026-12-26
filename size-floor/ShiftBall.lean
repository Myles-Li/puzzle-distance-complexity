-- SPDX-License-Identifier: MIT
-- 先按首段可用线号逐项计算覆盖列表长度，再将相同的列表作用于任意起点。
import ShiftBallForm

namespace Coverage.Shift

-- L n c 使用严格步数上限 k < n，所以 L 0 对应空表。
-- 读到某一轴时，该轴只允许编号小于 l 的线，另一轴仍有五条线。
def L (n : Nat) (c : Nat → Nat) : Prop :=
  ∀ (a : Bool) (l : Nat), l ≤ 5 →
    ∃ w : List B, w.length ≤ c l ∧ ∀ p k, F a l p k → k < n → p ∈ w

-- 每个允许的线号都可取正反两个方向。
private def dirs (a : Bool) (i : Fin 5) (b : Bool) (w : List B) : List B :=
  w.map (fun p => pack a i false b * p) ++ w.map (fun p => pack a i true b * p)

private theorem dirs_len (a : Bool) (i : Fin 5) (b : Bool) (w : List B) :
    (dirs a i b w).length = 2 * w.length := by
  simp only [dirs, List.length_append, List.length_map, Nat.two_mul]

private theorem dirs_mem (a : Bool) (i : Fin 5) (s b : Bool) {p : B} {w : List B}
    (h : p ∈ w) : pack a i s b * p ∈ dirs a i b w := by
  cases s
  · exact List.mem_append_of_mem_left _ (List.mem_map_of_mem _ h)
  · exact List.mem_append_of_mem_right _ (List.mem_map_of_mem _ h)

-- 首次只选轴 a。开放线号 i 后，若走一格，尾部用第 n+1 行；
-- 若走两格，尾部用第 n 行。尾部再次选轴 a 时线号必须小于 i。
def parts (u v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => parts u v i + 2 * v i + 2 * u i

variable {n : Nat} {u v : Nat → Nat}

private theorem first (hu : L n u) (hv : L (n+1) v) (a : Bool) (l : Nat) (hl : l ≤ 5) :
    ∃ w : List B, w.length ≤ parts u v l ∧
      ∀ i : Fin 5, i.val < l → ∀ p k s b, F a i.val p k → k + cost b < n+2 →
        pack a i s b * p ∈ w := by
  induction l with
  | zero =>
    refine ⟨[], Nat.le_refl _, ?_⟩
    intro i hi
    exact False.elim (Nat.not_lt_zero _ hi)
  | succ l ih =>
    let i : Fin 5 := ⟨l, hl⟩
    obtain ⟨w, cw, hw⟩ := ih (by omega)
    obtain ⟨x, cx, hx⟩ := hv a l (by omega)
    obtain ⟨y, cy, hy⟩ := hu a l (by omega)
    refine ⟨(w ++ dirs a i false x) ++ dirs a i true y, ?_, ?_⟩
    · rw [List.length_append, List.length_append, dirs_len, dirs_len, parts]
      omega
    intro j hj p k s b h size
    by_cases early : j.val < l
    · exact List.mem_append_of_mem_left _ (List.mem_append_of_mem_left _
        (hw j early p k s b h size))
    have e : j = i := Fin.ext (show j.val = l by omega)
    subst j
    cases b with
    | false =>
      change k + 1 < n + 2 at size
      exact List.mem_append_of_mem_left _ (List.mem_append_of_mem_right _
        (dirs_mem a i s false (hx p k h (by omega))))
    | true =>
      change k + 2 < n + 2 at size
      exact List.mem_append_of_mem_right _ (dirs_mem a i s true (hy p k h (by omega)))

-- 加入空序列和两种首轴。各列表可以重叠，长度相加仍是上界。
def advance (u v : Nat → Nat) (l : Nat) := 1 + parts u v l + parts u v 5

theorem grow {t : Nat → Nat} (hu : L n u) (hv : L (n+1) v)
    (h : ∀ i : Fin 6, advance u v i.val ≤ t i.val) : L (n+2) t := by
  intro a l hl
  obtain ⟨x, cx, hx⟩ := first hu hv a l hl
  obtain ⟨y, cy, hy⟩ := first hu hv (!a) 5 (Nat.le_refl _)
  refine ⟨1 :: (x ++ y), ?_, ?_⟩
  · have b : 1 + parts u v l + parts u v 5 ≤ t l := h ⟨l, Nat.lt_succ_of_le hl⟩
    rw [List.length_cons, List.length_append]
    omega
  intro p k word short
  cases word with
  | done => exact .head _
  | @push _ _ axis i q j s b ok tail =>
    apply List.Mem.tail
    by_cases same : a = axis
    · subst axis
      exact List.mem_append_of_mem_left _ (hx i (ok rfl) q j s b tail short)
    · have diff : axis = !a := by cases axis <;> cases a <;> simp_all
      subst axis
      exact List.mem_append_of_mem_right _ (hy i i.isLt q j s b tail short)

-- 六列对应本轴还允许的线数 0 到 5。每行只查前两行，避免展开整棵搜索树。
private def row (t0 t1 t2 t3 t4 t5 : Nat) : Nat → Nat
  | 0 => t0
  | 1 => t1
  | 2 => t2
  | 3 => t3
  | 4 => t4
  | _ => t5

private def table : Nat → Nat → Nat
  | 0 => row 0 0 0 0 0 0
  | 1 => row 1 1 1 1 1 1
  | 2 => row 11 13 15 17 19 21
  | 3 => row 161 185 213 245 281 321
  | 4 => row 2321 2665 3061 3517 4041 4641
  | 5 => row 33381 38345 44045 50593 58117 66761
  | 6 => row 480173 551577 633597 727809 836029 960345
  | 7 => row 6907333 7934441 9114285 10469569 12026373 13814665
  | 8 => row 99362373 114137385 131109421 150605185 172999941 198724745
  | 9 => row 1429332613 1641872025 1886015677 2166463089 2488612597 2858665225
  | 10 => row 20561020613 23618410585 27130429405 31164679601 35798816149 41122041225
  | 11 => row 295771304709 339752011161 390272576381 448305466545 514967751925 591542609417
  | _ => fun _ => 0

-- 只有十次转移、每次六列，都由内核按上式直接核对。
private theorem check : ∀ j : Fin 10, ∀ i : Fin 6,
    advance (table j.val) (table (j.val+1)) i.val ≤ table (j.val+2) i.val := by
  decide

private theorem ready : ∀ j, j ≤ 11 → L j (table j)
  | 0, _ => by
    intro _ l _
    exact ⟨[], Nat.zero_le _, fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | 1, _ => by
    intro _ l hl
    have v : ∀ i : Fin 6, 1 ≤ table 1 i.val := by decide
    refine ⟨[1], v ⟨l, Nat.lt_succ_of_le hl⟩, ?_⟩
    intro p k word short
    cases word with
    | done => exact .head _
    | push s b ok tail =>
      have := cost_pos b
      omega
  | j+2, h => grow (ready j (by omega)) (ready (j+1) (by omega)) (check ⟨j, by omega⟩)

theorem ten : ∃ w : List B, w.length ≤ 591542609417 ∧
    ∀ p k, k ≤ 10 → Rect.Steps k p → p ∈ w := by
  obtain ⟨w, hw, all⟩ := ready 11 (Nat.le_refl _) false 5 (Nat.le_refl _)
  refine ⟨w, hw, ?_⟩
  intro p k small walk
  obtain ⟨m, f, hm⟩ := normalize walk false
  exact all p m f (by omega)

end Coverage.Shift

namespace Coverage
open Rect.P

-- 从任意中心 x 出发。每个相对置换右乘 x 就是对应的终点。
theorem shiftBall (x : Rect.Board 5 5) :
    ∃ l : List (Rect.Board 5 5), l.length ≤ 591542609417 ∧
      ∀ y k, k ≤ 10 → Path loopEdge x y k → y ∈ l := by
  obtain ⟨w, hw, all⟩ := Shift.ten
  refine ⟨w.map (fun p => p * x), ?_, ?_⟩
  · rwa [List.length_map]
  intro y k short path
  have h := all (y * x.rev) k short (loopPath.mp path)
  exact List.mem_map.mpr ⟨_, h, by simp [assoc]⟩

end Coverage

#print axioms Coverage.Shift.grow
#print axioms Coverage.Shift.ten
#print axioms Coverage.shiftBall
