import TileCharge

/-! 任意若干有入口的矩形，沿环转动其余标签，按矩形面积计费。 -/
namespace TileCharge

-- 先独立核对整数矩形的格数。

def column (x y : Int) : Nat → List Cell
| 0 => []
| h+1 => (x, y + (h : Int)) :: column x y h

def grid (x y : Int) (h : Nat) : Nat → List Cell
| 0 => []
| w+1 => column (x + (w : Int)) y h ++ grid x y h w

theorem append_mem (i : Cell) (s t : List Cell) : i ∈ s ++ t ↔ i ∈ s ∨ i ∈ t := by
  induction s with
  | nil => simp
  | cons j s ih => simp [ih, or_assoc]

theorem unique_append (s t : List Cell) (hs : Unique s) (ht : Unique t)
    (dis : ∀ i, i ∈ s → i ∉ t) : Unique (s ++ t) := by
  induction s with
  | nil => exact ht
  | cons j s ih =>
    constructor
    · intro mem
      exact ((append_mem _ _ _).mp mem).elim hs.1 (dis _ (by simp))
    · exact ih hs.2 (fun i mi => dis i (by simp [mi]))

theorem column_count (x y : Int) (h : Nat) : (column x y h).length = h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [column, ih]

theorem column_mem (x y : Int) (h : Nat) (p : Cell) :
    p ∈ column x y h ↔ p.1 = x ∧ y ≤ p.2 ∧ p.2 < y + (h : Int) := by
  rcases p with ⟨i,j⟩
  induction h with
  | zero => simp [column]; omega
  | succ h ih => simp [column, ih]; omega

theorem column_unique (x y : Int) (h : Nat) : Unique (column x y h) := by
  induction h with
  | zero => exact True.intro
  | succ h ih =>
    constructor
    · intro mem
      have bad := ((column_mem _ _ _ _).mp mem).2.2
      exact (Int.lt_irrefl _) bad
    · exact ih

theorem grid_count (x y : Int) (h w : Nat) : (grid x y h w).length = w * h := by
  induction w with
  | zero => simp [grid]
  | succ w ih => simp [grid, column_count, ih, Nat.succ_mul, Nat.add_comm]

theorem grid_mem (x y : Int) (h w : Nat) (p : Cell) :
    p ∈ grid x y h w ↔ x ≤ p.1 ∧ p.1 < x + (w : Int) ∧ y ≤ p.2 ∧ p.2 < y + (h : Int) := by
  induction w with
  | zero => simp [grid]; omega
  | succ w ih =>
    rw [grid, append_mem, column_mem, ih]
    omega

theorem grid_unique (x y : Int) (h w : Nat) : Unique (grid x y h w) := by
  induction w with
  | zero => exact True.intro
  | succ w ih =>
    apply unique_append _ _ (column_unique _ _ _) ih
    intro i hi hj
    have e := ((column_mem _ _ _ _).mp hi).1
    have lt := ((grid_mem _ _ _ _ _).mp hj).2.1
    omega

def without (i : Cell) : List Cell → List Cell
| [] => []
| j :: s => if j = i then s else j :: without i s

theorem without_length (i : Cell) (s : List Cell) (mem : i ∈ s) :
    (without i s).length + 1 = s.length := by
  induction s with
  | nil => simp at mem
  | cons j s ih =>
    by_cases e : j = i
    · simp [without, e]
    · have tail := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
      simp [without, e, tail]

theorem without_mem {i j : Cell} (s : List Cell) (ne : j ≠ i)
    (mem : j ∈ s) : j ∈ without i s := by
  induction s with
  | nil => simp at mem
  | cons k s ih =>
    by_cases e : k = i
    · subst k
      simpa [without] using ((List.mem_cons.mp mem).resolve_left ne)
    · rw [without, if_neg e]
      exact List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right ih)

theorem subset_length (s t : List Cell) (hu : Unique s) (sub : ∀ i, i ∈ s → i ∈ t) :
    s.length ≤ t.length := by
  induction s generalizing t with
  | nil => simp
  | cons i s ih =>
    have lt := without_length i t (sub i (by simp))
    have small : ∀ j, j ∈ s → j ∈ without i t := by
      intro j mj
      have ne : j ≠ i := fun eq => hu.1 (eq ▸ mj)
      exact without_mem t ne (sub j (by simp [mj]))
    have rest := ih _ hu.2 small
    rw [List.length_cons]
    omega

def Rect.width (r : Rect) : Nat := (r.hi.1 - r.lo.1 + 1).toNat
def Rect.height (r : Rect) : Nat := (r.hi.2 - r.lo.2 + 1).toNat
def Rect.area (r : Rect) : Nat := r.width * r.height

theorem Rect.count (r : Rect) (s : List Cell) (hu : Unique s)
    (cover : ∀ i, Inside r i ↔ i ∈ s) : s.length = r.area := by
  let t := grid r.lo.1 r.lo.2 r.height r.width
  have negzero (x : Int) (hx : ¬ 0 ≤ x) : x.toNat = 0 := by
    cases x with
    | ofNat n =>
      change ¬ 0 ≤ (n : Int) at hx
      omega
    | negSucc => rfl
  have mem : ∀ i, i ∈ t ↔ i ∈ s := by
    intro i
    change i ∈ grid r.lo.1 r.lo.2 r.height r.width ↔ i ∈ s
    rw [← cover, grid_mem]
    unfold Inside Rect.height Rect.width
    by_cases x : 0 ≤ r.hi.1-r.lo.1+1
    · rw [Int.toNat_of_nonneg x]
      by_cases y : 0 ≤ r.hi.2-r.lo.2+1
      · rw [Int.toNat_of_nonneg y]
        omega
      · rw [negzero _ y]
        omega
    · rw [negzero _ x]
      omega
  have ht : Unique t := grid_unique _ _ _ _
  have f := subset_length s t hu (fun i => (mem i).mpr)
  have g := subset_length t s ht (fun i => (mem i).mp)
  have at' : t.length = r.area := grid_count _ _ _ _
  omega

-- 一个有入口的环列出从第一枚数字块到最后一枚的次序。
-- 每枚数字块移向下一格。末块沿跳过入口的短路移回首格。
structure Ring where
  rect : Rect
  g : Cell
  p : Cell
  tail : List Cell

def Ring.support (r : Ring) : List Cell := r.p :: r.tail
def Ring.labels (r : Ring) : List Cell := r.g :: r.support

def Follow (c : Arr) (g p : Cell) : Cell → List Cell → Prop
| i, [] => Adj i g ∧ i ≠ p ∧ c i = p
| i, j :: s => Adj i j ∧ c i = j ∧ Follow c g p j s

def Ring.cycled (r : Ring) (c : Arr) : Prop :=
  Unique r.labels ∧ (∀ i, Inside r.rect i ↔ i ∈ r.labels) ∧
    c r.g = r.g ∧ Adj r.p r.g ∧ Follow c r.g r.p r.p r.tail

theorem adj_md {x y : Cell} (h : Adj x y) : MD x y = 1 := by
  unfold Adj at h
  unfold MD
  omega

theorem via_gate {x y g : Cell} (hx : Adj x g) (hy : Adj y g) (ne : x ≠ y) :
    MD x y = 2 := by
  rcases x with ⟨x₁,x₂⟩
  rcases y with ⟨y₁,y₂⟩
  simp [Adj, MD] at *
  omega

theorem Follow.need_one {c : Arr} {g p i : Cell} {s : List Cell}
    (h : Follow c g p i s) (ep : Adj p g) : need id c (i :: s) = (i :: s).length + 1 := by
  induction s generalizing i with
  | nil =>
    obtain ⟨ei, ne, eq⟩ := h
    simp [need, eq, via_gate ei ep ne]
  | cons j s ih =>
    obtain ⟨e, eq, hj⟩ := h
    rw [need, ih hj]
    simp [eq, adj_md e]
    omega

theorem Follow.first_changed {c : Arr} {g p i : Cell} {s : List Cell}
    (h : Follow c g p i s) : i ≠ c i := by
  cases s with
  | nil =>
    obtain ⟨_, ne, eq⟩ := h
    rwa [eq]
  | cons j s =>
    obtain ⟨e, eq, _⟩ := h
    have h1 := adj_md e
    rw [eq]
    intro bad
    rw [bad] at h1
    simp [MD] at h1

theorem Follow.stays {c : Arr} {g p i : Cell} {s : List Cell}
    (h : Follow c g p i s) (j : Cell) (mem : j ∈ i :: s) :
    c j = p ∨ c j ∈ i :: s := by
  induction s generalizing i with
  | nil =>
    obtain ⟨_, _, eq⟩ := h
    simp at mem
    exact Or.inl (mem ▸ eq)
  | cons k s ih =>
    obtain ⟨_, eq, hk⟩ := h
    rcases List.mem_cons.mp mem with rfl | jm
    · exact Or.inr (by simp [eq])
    · exact (ih hk jm).imp_right (fun h' => List.mem_cons.mpr (Or.inr h'))

theorem Ring.cycled.area_charge {r : Ring} {c : Arr} (hc : r.cycled c) :
    need id c r.support = r.rect.area ∧ need id c r.labels = r.rect.area := by
  obtain ⟨u, cv, gg, ep, chain⟩ := hc
  have n := r.rect.count r.labels u cv
  have m : need id c r.support = r.rect.area := by
    rw [← n, Ring.labels, List.length_cons]
    exact chain.need_one ep
  exact ⟨m, by rw [Ring.labels, need, gg, m]; simp [MD]⟩

theorem Ring.cycled.stays {r : Ring} {c : Arr} (hc : r.cycled c)
    (i : Cell) (mem : i ∈ r.labels) : Inside r.rect (c i) := by
  obtain ⟨_, cv, gg, _, chain⟩ := hc
  rw [cv]
  rcases List.mem_cons.mp mem with rfl | mi
  · rw [gg]
    simp [Ring.labels]
  · rcases chain.stays i mi with back | within
    · rw [back]
      simp [Ring.labels, Ring.support]
    · exact List.mem_cons.mpr (Or.inr within)

theorem Run.ring_charge {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (r : Ring) (out : β ∉ r.labels) (hc : r.cycled c) : r.rect.area + 2 ≤ bill r.labels xs := by
  have changed : ∃ i, i ∈ r.labels ∧ id i ≠ c i :=
    ⟨r.p, by simp [Ring.labels, Ring.support], hc.2.2.2.2.first_changed⟩
  have cst := h.box_bill r.rect r.labels out hc.2.1 hc.stays changed
  rwa [hc.area_charge.2] at cst

theorem Run.root_ring_charge {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (r : Ring) (root : β = r.g) (hc : r.cycled c) : r.rect.area ≤ bill r.support xs := by
  have out : β ∉ r.support := root.symm ▸ hc.1.1
  have cst := h.need_le r.support out
  rwa [hc.area_charge.1] at cst

def ringLabels : List Ring → List Cell
| [] => []
| r :: rs => r.labels ++ ringLabels rs

def areas : List Ring → Nat
| [] => 0
| r :: rs => r.rect.area + areas rs

theorem Run.ring_sum {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (rs : List Ring) (ok : ∀ r, r ∈ rs → β ∉ r.labels ∧ r.cycled c) :
    areas rs + 2 * rs.length ≤ bill (ringLabels rs) xs := by
  induction rs with
  | nil => simp [areas, ringLabels, bill]
  | cons r rs ih =>
    obtain ⟨out, cyc⟩ := ok r (by simp)
    have head := h.ring_charge r out cyc
    have rest := ih (fun j mj => ok j (by simp [mj]))
    rw [ringLabels, bill_append, List.length_cons, areas]
    omega

-- 全局合成，面积已在 Rect.count 从长乘宽证明，不把曼哈顿和写成假设。
theorem Run.rect_total {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (r : Ring) (rs : List Ring) (f : List Cell)
    (root : β = r.g) (rcyc : r.cycled c)
    (ok : ∀ j, j ∈ rs → β ∉ j.labels ∧ j.cycled c)
    (external : ∀ i, i ∈ f → i ≠ β ∧ c i = i ∧ i ∈ visits β id xs)
    (disjoint : Unique (r.support ++ ringLabels rs ++ f)) :
    r.rect.area + areas rs + 2 * rs.length + 2 * f.length ≤ xs.length := by
  have a := h.root_ring_charge r root rcyc
  have b := h.ring_sum rs ok
  have d := h.outside_pairs f external
  have upper := bill_le_length _ xs disjoint
  rw [bill_append, bill_append] at upper
  omega

#print axioms Rect.count
#print axioms Ring.cycled.area_charge
#print axioms Run.rect_total

end TileCharge
