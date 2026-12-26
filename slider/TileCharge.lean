import Init

/-! 标准滑块拼图的逐块计费。坐标取整数，棋盘外的标签固定。 -/
namespace TileCharge

abbrev Cell := Int × Int

def MD (p q : Cell) : Nat :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

def Adj (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ (p.2+1 = q.2 ∨ p.2 = q.2+1)) ∨
  (p.2 = q.2 ∧ (p.1+1 = q.1 ∨ p.1 = q.1+1))

structure Rect where
  lo : Cell
  hi : Cell

def Inside (o : Rect) (p : Cell) : Prop :=
  o.lo.1 ≤ p.1 ∧ p.1 ≤ o.hi.1 ∧ o.lo.2 ≤ p.2 ∧ p.2 ≤ o.hi.2

theorem adjacent_lip {x y z : Cell} (h : Adj x y) :
    MD y z ≤ MD x z + 1 := by
  unfold MD
  unfold Adj at h
  omega

theorem exit_cost {o : Rect} {p q y : Cell} (hp : Inside o p) (hq : Inside o q)
    (hy : ¬ Inside o y) (h : Adj y p) : MD p q + 1 ≤ MD y q := by
  unfold MD
  unfold Inside at *
  unfold Adj at h
  omega

-- 棋盘由初始位置标签到当前位置的映射给出。β 是空格原来的位置。
abbrev Arr := Cell → Cell

def Inj (a : Arr) : Prop := ∀ x y, a x = a y → x = y

def slide (β t : Cell) (a : Arr) (i : Cell) : Cell :=
  if i = β then a t else if i = t then a β else a i

theorem slide_inj {β t : Cell} {a : Arr} (ha : Inj a) (ht : t ≠ β) :
    Inj (slide β t a) := by
  intro x y h
  unfold slide at h
  split at h <;> split at h <;> try split at h <;> try split at h
  all_goals
    have he := ha _ _ h
    first | exact he | simp_all

-- 走法直接记为序列，每项是本次被滑入空格的那一块的初始标签。
inductive Run (β : Cell) : Arr → List Cell → Arr → Prop
| nil (a : Arr) : Run β a [] a
| cons {a c : Arr} {t : Cell} {xs : List Cell}
    (nt : t ≠ β) (e : Adj (a β) (a t))
    (tail : Run β (slide β t a) xs c) : Run β a (t :: xs) c

def moves (i : Cell) : List Cell → Nat
| [] => 0
| t :: xs => (if i = t then 1 else 0) + moves i xs

theorem Run.cost {β : Cell} {a c : Arr} {xs : List Cell} (h : Run β a xs c)
    (i : Cell) (ni : i ≠ β) : MD (a i) (c i) ≤ moves i xs := by
  induction h with
  | nil a => simp [MD, moves]
  | @cons a c t xs nt e _ ih =>
    by_cases eq : i = t
    · subst t
      simp [slide, ni] at ih
      simp [moves]
      have hstep := adjacent_lip (z := c i) e
      omega
    · simpa [moves, eq, slide, ni] using ih

-- 静止到同一终点且中途被移动过的数字块至少支付两步。
theorem Run.fixed {β : Cell} {a c : Arr} {xs : List Cell} (h : Run β a xs c)
    (i : Cell) (ni : i ≠ β) (same : a i = c i) (pos : 0 < moves i xs) :
    2 ≤ moves i xs := by
  induction h with
  | nil => simp [moves] at pos
  | @cons a c t xs nt e tail ih =>
    by_cases eq : i = t
    · subst t
      have rest := tail.cost i ni
      simp [slide, ni, ← same] at rest
      unfold Adj at e
      unfold MD at rest
      simp [moves]
      omega
    · simp [moves, eq] at pos ⊢
      exact ih (by simp [slide, ni, eq, same]) pos

-- visits 含起点和终点，故对空格自身不使用下面的正次数结论。
def visits (β : Cell) (a : Arr) : List Cell → List Cell
| [] => [a β]
| t :: xs => a β :: visits β (slide β t a) xs

theorem Run.touched {β : Cell} {a c : Arr} {xs : List Cell} (h : Run β a xs c)
    (i : Cell) (ni : i ≠ β) (ha : Inj a) (mem : a i ∈ visits β a xs) :
    0 < moves i xs := by
  induction h with
  | nil =>
    simp [visits] at mem
    exact False.elim (ni (ha _ _ mem))
  | @cons a _c t xs nt _e _ ih =>
    by_cases eq : i = t
    · simp [moves, eq]
      omega
    · simp [visits] at mem
      have mem' := mem.resolve_left (fun e' => ni (ha _ _ e'))
      simp [moves, eq]
      exact ih (slide_inj ha nt) (by simpa [slide, ni, eq] using mem')

-- 任意轴向矩形内非平凡重排都要有一块先离开该矩形。
theorem Run.first_exit {β : Cell} {a c : Arr} {xs : List Cell} (h : Run β a xs c)
    (o : Rect) (s : List Cell) (out : β ∉ s)
    (cover : ∀ i, Inside o (a i) ↔ i ∈ s)
    (stay : ∀ i, i ∈ s → Inside o (c i))
    (changed : ∃ i, i ∈ s ∧ a i ≠ c i) :
    ∃ i, i ∈ s ∧ MD (a i) (c i) + 2 ≤ moves i xs := by
  induction h with
  | nil =>
    obtain ⟨i, _, ne⟩ := changed
    exact False.elim (ne rfl)
  | @cons a c t xs nt e tail ih =>
    by_cases mem : t ∈ s
    · refine ⟨t, mem, ?_⟩
      have hex := exit_cost ((cover t).2 mem) (stay t mem) (fun z => out ((cover β).1 z)) e
      have rest := tail.cost t nt
      simp [slide, nt] at rest
      simp [moves]
      omega
    · have fixed : ∀ i, i ∈ s → slide β t a i = a i := by
        intro i mi
        have nb : i ≠ β := fun eq => out (eq ▸ mi)
        have nd : i ≠ t := fun eq => mem (eq ▸ mi)
        simp [slide, nb, nd]
      have same : ∀ i, Inside o (slide β t a i) ↔ i ∈ s := by
        intro i
        by_cases hβ : i = β
        · subst i
          simp [slide, cover, mem, out]
        by_cases ht : i = t
        · subst i
          simp [slide, nt, cover, mem, out]
        simp [slide, hβ, ht, cover]
      obtain ⟨i, mi, ne⟩ := changed
      obtain ⟨j, mj, hj⟩ := ih same stay ⟨i, mi, by rwa [fixed i mi]⟩
      rw [fixed j mj] at hj
      have nd : j ≠ t := fun eq => mem (eq ▸ mj)
      exact ⟨j, mj, by simpa [moves, nd] using hj⟩

-- 对标签表收费，分摊器本身不假设标签表无重复。
def bill : List Cell → List Cell → Nat
| [], _ => 0
| i :: s, xs => moves i xs + bill s xs

def need (a c : Arr) : List Cell → Nat
| [] => 0
| i :: s => MD (a i) (c i) + need a c s

theorem Run.need_le {β : Cell} {a c : Arr} {xs : List Cell} (h : Run β a xs c)
    (s : List Cell) (out : β ∉ s) : need a c s ≤ bill s xs := by
  induction s with
  | nil => exact Nat.le_refl 0
  | cons i s ih =>
    have ni : i ≠ β := by
      intro e
      subst i
      exact out (by simp)
    have no : β ∉ s := fun m => out (by simp [m])
    exact Nat.add_le_add (h.cost i ni) (ih no)

theorem Run.excess {β : Cell} {a c : Arr} {xs : List Cell} (h : Run β a xs c)
    (s : List Cell) (out : β ∉ s) (t : Cell) (mem : t ∈ s)
    (extra : MD (a t) (c t) + 2 ≤ moves t xs) :
    need a c s + 2 ≤ bill s xs := by
  induction s with
  | nil => simp at mem
  | cons i s ih =>
    have ni : i ≠ β := by
      intro e
      subst i
      exact out (by simp)
    have no : β ∉ s := fun m => out (by simp [m])
    simp [need, bill]
    rcases List.mem_cons.mp mem with eq | mem'
    · subst i
      have rest := h.need_le s no
      omega
    · have head := h.cost i ni
      have rest := ih no mem'
      omega

theorem Run.box_bill {β : Cell} {a c : Arr} {xs : List Cell} (h : Run β a xs c)
    (o : Rect) (s : List Cell) (out : β ∉ s)
    (cover : ∀ i, Inside o (a i) ↔ i ∈ s)
    (stay : ∀ i, i ∈ s → Inside o (c i))
    (changed : ∃ i, i ∈ s ∧ a i ≠ c i) :
    need a c s + 2 ≤ bill s xs := by
  obtain ⟨t, mem, extra⟩ := h.first_exit o s out cover stay changed
  exact h.excess s out t mem extra

-- 八种朝向均由反射和交换两条轴给出。g 是不参加三循环的入口格。
structure Mark where
  lo : Cell
  fx : Bool
  fy : Bool
  rev : Bool

def bit (a : Bool) : Int := if a then 1 else 0

def Mark.rect (m : Mark) : Rect := ⟨m.lo, (m.lo.1+1, m.lo.2+1)⟩
def Mark.a (m : Mark) : Cell := (m.lo.1 + bit m.fx, m.lo.2 + bit m.fy)
def Mark.g (m : Mark) : Cell := (m.lo.1 + bit (!m.fx), m.lo.2 + bit (!m.fy))
def Mark.u (m : Mark) : Cell := (m.lo.1 + bit (!m.fx), m.lo.2 + bit m.fy)
def Mark.v (m : Mark) : Cell := (m.lo.1 + bit m.fx, m.lo.2 + bit (!m.fy))
def Mark.b (m : Mark) : Cell := if m.rev then m.v else m.u
def Mark.d (m : Mark) : Cell := if m.rev then m.u else m.v
def Mark.support (m : Mark) : List Cell := [m.a, m.b, m.d]
def Mark.labels (m : Mark) : List Cell := [m.a, m.b, m.d, m.g]

def Mark.cycled (m : Mark) (c : Arr) : Prop :=
  c m.a = m.b ∧ c m.b = m.d ∧ c m.d = m.a ∧ c m.g = m.g

theorem Mark.cover (m : Mark) (i : Cell) : Inside m.rect i ↔ i ∈ m.labels := by
  rcases m with ⟨⟨x,y⟩, fx, fy, rev⟩
  rcases i with ⟨p,q⟩
  cases fx <;> cases fy <;> cases rev <;>
    simp [Inside, Mark.rect, Mark.labels, Mark.a, Mark.b, Mark.d,
      Mark.g, Mark.u, Mark.v, bit] <;> omega

theorem Mark.distances (m : Mark) : MD m.a m.b = 1 ∧ MD m.b m.d = 2 ∧
    MD m.d m.a = 1 ∧ m.g ∉ m.support := by
  rcases m with ⟨⟨x,y⟩, fx, fy, rev⟩
  cases fx <;> cases fy <;> cases rev <;>
    simp [MD, Mark.a, Mark.b, Mark.d, Mark.g, Mark.u, Mark.v, Mark.support, bit] <;> omega

theorem Mark.need_four (m : Mark) {c : Arr} (hc : m.cycled c) :
    need id c m.support = 4 ∧ need id c m.labels = 4 := by
  obtain ⟨ab, bd, da, gg⟩ := hc
  obtain ⟨e, f, k, _⟩ := m.distances
  have h0 : MD m.g m.g = 0 := by simp [MD]
  simp [Mark.support, Mark.labels, need, ab, bd, da, gg, e, f, k, h0]

theorem Run.six {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (m : Mark) (out : β ∉ m.labels) (hc : m.cycled c) : 6 ≤ bill m.labels xs := by
  have stay : ∀ i, i ∈ m.labels → Inside m.rect (c i) := by
    intro i hi
    rw [m.cover]
    obtain ⟨ab, bd, da, gg⟩ := hc
    simp [Mark.labels] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp [Mark.labels, ab, bd, da, gg]
  have ne : id m.a ≠ c m.a := by
    have hh := m.distances.1
    rw [hc.1]
    intro eq
    change m.a = m.b at eq
    rw [eq] at hh
    simp [MD] at hh
  have charge := h.box_bill m.rect m.labels out m.cover stay
    ⟨m.a, by simp [Mark.labels], ne⟩
  rwa [(m.need_four hc).2] at charge

theorem Run.root_four {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (m : Mark) (root : β = m.g) (hc : m.cycled c) : 4 ≤ bill m.support xs := by
  have out : β ∉ m.support := root.symm ▸ m.distances.2.2.2
  have charge := h.need_le m.support out
  rwa [(m.need_four hc).1] at charge

-- 分组相加时要求标签无重。使用递归定义以免依赖标准库之外的模块。
def Unique : List Cell → Prop
| [] => True
| i :: s => i ∉ s ∧ Unique s

theorem bill_append (s t xs : List Cell) :
    bill (s ++ t) xs = bill s xs + bill t xs := by
  induction s with
  | nil => simp [bill]
  | cons i s ih => simp [bill, ih, Nat.add_assoc]

theorem bill_step (s : List Cell) (t : Cell) (xs : List Cell) (hu : Unique s) :
    bill s (t :: xs) = (if t ∈ s then 1 else 0) + bill s xs := by
  induction s with
  | nil => simp [bill]
  | cons i s ih =>
    have ni := hu.1
    have recbill := ih hu.2
    by_cases he : i = t
    · subst i
      simp [bill, moves, recbill, ni, Nat.add_assoc]
    · have hr : t ≠ i := Ne.symm he
      by_cases hm : t ∈ s
      · simp [bill, moves, he, hr, hm, recbill]
        omega
      · simp [bill, moves, he, hr, hm, recbill]

theorem bill_empty (s : List Cell) : bill s [] = 0 := by
  induction s with
  | nil => rfl
  | cons _i s ih => simp [bill, moves, ih]

theorem bill_le_length (s xs : List Cell) (hu : Unique s) : bill s xs ≤ xs.length := by
  induction xs with
  | nil => simp [bill_empty]
  | cons t xs ih =>
    rw [bill_step _ _ _ hu, List.length_cons]
    split <;> omega

def coverList : List Mark → List Cell
| [] => []
| m :: ms => m.labels ++ coverList ms

theorem Run.sixes {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (ms : List Mark) (ok : ∀ m, m ∈ ms → β ∉ m.labels ∧ m.cycled c) :
    6 * ms.length ≤ bill (coverList ms) xs := by
  induction ms with
  | nil => simp [coverList, bill]
  | cons m ms ih =>
    obtain ⟨out, cyc⟩ := ok m (by simp)
    have head := h.six m out cyc
    have rest := ih (fun j mj => ok j (by simp [mj]))
    rw [coverList, bill_append, List.length_cons]
    omega

theorem Run.outside_pairs {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (f : List Cell) (ok : ∀ i, i ∈ f → i ≠ β ∧ c i = i ∧ i ∈ visits β id xs) :
    2 * f.length ≤ bill f xs := by
  induction f with
  | nil => simp [bill]
  | cons i f ih =>
    obtain ⟨ni, fixed, mem⟩ := ok i (by simp)
    have head := h.fixed i ni fixed.symm (h.touched i ni (fun _ _ eq => eq) mem)
    have rest := ih (fun j mj => ok j (by simp [mj]))
    rw [bill, List.length_cons]
    omega

-- 主结论。根方块的入口是空格。其他方块和外部受访格互不重叠。
theorem Run.total {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (r : Mark) (ms : List Mark) (f : List Cell)
    (root : β = r.g) (rcyc : r.cycled c)
    (ok : ∀ m, m ∈ ms → β ∉ m.labels ∧ m.cycled c)
    (external : ∀ i, i ∈ f → i ≠ β ∧ c i = i ∧ i ∈ visits β id xs)
    (disjoint : Unique (r.support ++ coverList ms ++ f)) :
    4 + 6 * ms.length + 2 * f.length ≤ xs.length := by
  have a := h.root_four r root rcyc
  have b := h.sixes ms ok
  have d := h.outside_pairs f external
  have upper := bill_le_length _ xs disjoint
  rw [bill_append, bill_append] at upper
  omega

#print axioms Run.box_bill
#print axioms Run.six
#print axioms Run.root_four
#print axioms Run.outside_pairs
#print axioms Run.total

end TileCharge
