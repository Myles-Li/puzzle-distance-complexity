import TileCharge

/-! 六步达到下界时，第一枚被滑动的本区标签必须是入口本身。 -/
namespace TileCharge

-- 给三格路径 d—a—b 编号 −1,0,1。入口 g 的编号也为 0。
def axis (f : Bool) (x o : Int) : Int := if f then o+1-x else x-o

def Mark.rank (m : Mark) (p : Cell) : Int :=
  let i := axis m.fx p.1 m.lo.1
  let j := axis m.fy p.2 m.lo.2
  if m.rev then j-i else i-j

theorem Mark.rank_values (m : Mark) :
    m.rank m.a = 0 ∧ m.rank m.b = 1 ∧ m.rank m.d = -1 ∧ m.rank m.g = 0 := by
  rcases m with ⟨⟨x,y⟩, fx, fy, rev⟩
  cases fx <;> cases fy <;> cases rev <;>
    simp [Mark.rank, axis, Mark.a, Mark.b, Mark.d, Mark.u, Mark.v, Mark.g, bit] <;> omega

theorem Mark.lip (m : Mark) {p q : Cell} (h : Adj p q) :
    m.rank p ≤ m.rank q + 1 ∧ m.rank q ≤ m.rank p + 1 := by
  rcases m with ⟨⟨x,y⟩, fx, fy, rev⟩
  unfold Adj at h
  cases fx <;> cases fy <;> cases rev <;> simp [Mark.rank, axis] <;> omega

-- b 的两个外邻均在编号 2 上。
theorem Mark.b_exit (m : Mark) {p : Cell} (h : Adj p m.b)
    (out : ¬ Inside m.rect p) : m.rank p = 2 := by
  rcases m with ⟨⟨x,y⟩, fx, fy, rev⟩
  cases fx <;> cases fy <;> cases rev <;>
    simp [Mark.rank, axis, Mark.rect, Mark.b, Mark.u, Mark.v, bit, Inside, Adj] at * <;> omega

-- 距 d 至多 1 且编号为 0，只有 a 与 g 两种可能。
theorem Mark.near_d (m : Mark) {p : Cell} (h : MD p m.d ≤ 1)
    (zero : m.rank p = 0) : p = m.a ∨ p = m.g := by
  rcases m with ⟨⟨x,y⟩, fx, fy, rev⟩
  rcases p with ⟨x',y'⟩
  cases fx <;> cases fy <;> cases rev <;>
    simp [Mark.rank, axis, MD, Mark.a, Mark.d, Mark.g, Mark.u, Mark.v, bit] at * <;> omega

theorem Mark.support_inside (m : Mark) {i : Cell} (hi : Inside m.rect i)
    (ng : i ≠ m.g) : i = m.a ∨ i = m.b ∨ i = m.d := by
  simpa [Mark.labels, ng] using (m.cover i).mp hi

theorem Mark.gate_ne (m : Mark) : m.a ≠ m.g ∧ m.b ≠ m.g ∧ m.d ≠ m.g := by
  have h := m.distances.2.2.2
  simp [Mark.support] at h
  exact ⟨Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩

theorem Mark.in3 (m : Mark) :
    Inside m.rect m.a ∧ Inside m.rect m.b ∧ Inside m.rect m.d := by
  simp [m.cover, Mark.labels]

theorem Mark.unique_rank (m : Mark) {x y : Cell}
    (hx : Inside m.rect x) (hy : Inside m.rect y) (nx : x ≠ m.g) (ny : y ≠ m.g)
    (nxy : x ≠ y) : m.rank x ≠ m.rank y := by
  obtain ⟨ha, hb, hd, _⟩ := m.rank_values
  rcases m.support_inside hx nx with rfl | rfl | rfl <;>
    rcases m.support_inside hy ny with rfl | rfl | rfl <;>
      first | exact False.elim (nxy rfl) | omega

-- 用曼哈顿下界恰付清的数字块，每一步后仍然恰付清且不会离开矩形。
theorem Mark.opt_step (m : Mark) {β t i : Cell} {a c : Arr} {xs : List Cell}
    (ni : i ≠ β) (e : Adj (a β) (a t)) (tail : Run β (slide β t a) xs c)
    (start : Inside m.rect (a i)) (finish : Inside m.rect (c i))
    (opt : moves i (t :: xs) ≤ MD (a i) (c i)) :
    Inside m.rect (slide β t a i) ∧ moves i xs ≤ MD (slide β t a i) (c i) := by
  by_cases it : i = t
  · subst t
    have rest := tail.cost i ni
    simp [moves, slide, ni] at opt rest ⊢
    constructor
    · by_cases good : Inside m.rect (a β)
      · exact good
      · have bad := exit_cost start finish good e
        omega
    · have h := adjacent_lip (z := c i) e
      omega
  · simp [moves, slide, ni, it] at opt ⊢
    exact ⟨start, opt⟩

theorem Mark.slide_order (m : Mark) {β t i j : Cell} {a : Arr}
    (ni : i ≠ β) (nj : j ≠ β) (e : Adj (a β) (a t)) (xy : m.rank (a i) < m.rank (a j))
    (dif : m.rank (slide β t a i) ≠ m.rank (slide β t a j)) :
    m.rank (slide β t a i) < m.rank (slide β t a j) := by
  have lip := m.lip e
  by_cases it : i = t
  · subst t
    have ji : j ≠ i := by
      intro eq
      subst j
      omega
    simp [slide, ni, nj, ji] at dif ⊢
    omega
  by_cases jt : j = t
  · subst t
    simp [slide, ni, nj, it] at dif ⊢
    omega
  simpa [slide, ni, nj, it, jt] using xy

theorem moved_ne {a : Arr} (ha : Inj a) {g i : Cell}
    (ng : i ≠ g) (hg : a g = g) : a i ≠ g := by
  intro eq
  exact ng (ha _ _ (eq.trans hg.symm))

-- 两块若始终只能在三格路径上沿最短方式移动，就不能相互超车。
theorem Run.order {β : Cell} {a c : Arr} {xs : List Cell} (h : Run β a xs c)
    (m : Mark) (ha : Inj a) (hg : a m.g = m.g) (ng : m.g ≠ β) (fg : moves m.g xs = 0)
    (i j : Cell) (ni : i ≠ β) (nj : j ≠ β) (gi : i ≠ m.g) (gj : j ≠ m.g)
    (ai : Inside m.rect (a i)) (aj : Inside m.rect (a j))
    (ci : Inside m.rect (c i)) (cj : Inside m.rect (c j))
    (oi : moves i xs ≤ MD (a i) (c i)) (oj : moves j xs ≤ MD (a j) (c j))
    (xy : m.rank (a i) < m.rank (a j)) : m.rank (c i) < m.rank (c j) := by
  induction h with
  | nil => exact xy
  | @cons a c t xs nt e tail ih =>
    have gt : m.g ≠ t := by
      intro eq
      simp [moves, eq] at fg
      omega
    have hg' : slide β t a m.g = m.g := by simp [slide, ng, gt, hg]
    have ha' := slide_inj ha nt
    simp [moves, gt] at fg
    obtain ⟨ai', oi'⟩ := m.opt_step ni e tail ai ci oi
    obtain ⟨aj', oj'⟩ := m.opt_step nj e tail aj cj oj
    have ij : i ≠ j := by
      intro h'
      subst j
      omega
    have dif := m.unique_rank ai' aj' (moved_ne ha' gi hg') (moved_ne ha' gj hg')
      (fun eq => ij (ha' _ _ eq))
    exact ih ha' hg' fg ai' aj' ci cj oi' oj' (m.slide_order ni nj e xy dif)

theorem Mark.outside (m : Mark) {β : Cell} (out : β ∉ m.labels) :
    m.a ≠ β ∧ m.b ≠ β ∧ m.d ≠ β ∧ m.g ≠ β := by
  simp [Mark.labels] at out
  exact ⟨Ne.symm out.1, Ne.symm out.2.1, Ne.symm out.2.2.1, Ne.symm out.2.2.2⟩

-- 顶格和底格都由另外两块占据时，已处在 a 的对角块无法完成最后一步。
theorem Run.center_impossible {β : Cell} {a c : Arr} {xs : List Cell} (h : Run β a xs c)
    (m : Mark) (out : β ∉ m.labels) (hc : m.cycled c)
    (ha : Inj a) (hg : a m.g = m.g) (fg : moves m.g xs = 0)
    (ia : Inside m.rect (a m.a)) (id' : Inside m.rect (a m.d))
    (oa : moves m.a xs ≤ MD (a m.a) (c m.a))
    (od : moves m.d xs ≤ MD (a m.d) (c m.d))
    (zero : m.rank (a m.b) = 0) (budget : moves m.b xs ≤ 1) : False := by
  obtain ⟨na, nb, nd, ng⟩ := m.outside out
  obtain ⟨ga, gb, gd⟩ := m.gate_ne
  obtain ⟨ra, rb, rd, _⟩ := m.rank_values
  obtain ⟨sa, sb, sd⟩ := m.in3
  have mn : MD (a m.b) m.d ≤ 1 := by
    rw [← hc.2.1]
    exact Nat.le_trans (h.cost m.b nb) budget
  have ba := (m.near_d mn zero).resolve_right (moved_ne ha gb hg)
  have ib : Inside m.rect (a m.b) := by rw [ba]; exact sa
  have ob : moves m.b xs ≤ MD (a m.b) (c m.b) := by
    rw [ba, hc.2.1]
    have sym : MD m.a m.d = MD m.d m.a := by unfold MD; omega
    rw [sym, m.distances.2.2.1]
    exact budget
  have avoidA : a m.a ≠ m.a := by
    intro h'
    have e := ha _ _ (h'.trans ba.symm)
    rw [e] at ra
    omega
  have avoidD : a m.d ≠ m.a := by
    intro h'
    have e := ha _ _ (h'.trans ba.symm)
    rw [e] at rd
    omega
  have xa := (m.support_inside ia (moved_ne ha ga hg)).resolve_left avoidA
  have xd := (m.support_inside id' (moved_ne ha gd hg)).resolve_left avoidD
  have slots : a m.a = m.d ∨ a m.d = m.d := by
    rcases xa with pa | pa
    · rcases xd with pd | pd
      · have e := ha _ _ (pa.trans pd.symm)
        rw [e] at ra
        omega
      · exact Or.inr pd
    · exact Or.inl pa
  have ca : Inside m.rect (c m.a) := by rw [hc.1]; exact sb
  have cb : Inside m.rect (c m.b) := by rw [hc.2.1]; exact sd
  have cd : Inside m.rect (c m.d) := by rw [hc.2.2.1]; exact sa
  rcases slots with old | old
  · have wrong := h.order m ha hg ng fg m.a m.b na nb ga gb ia ib ca cb oa ob
      (by rw [old, rd, zero]; decide)
    rw [hc.1, hc.2.1, rb, rd] at wrong
    omega
  · have wrong := h.order m ha hg ng fg m.d m.b nd nb gd gb id' ib cd cb od ob
      (by rw [old, rd, zero]; decide)
    rw [hc.2.2.1, hc.2.1, ra, rd] at wrong
    omega

-- 对角块若曾从 b 走到区外，限余三步时其编号必须每步下降。
-- 因而在编号第一次达到 0 时，它距 d 至多一步，触发上面的阻塞。
theorem Run.outer_impossible {β : Cell} {a c : Arr} {xs : List Cell} (h : Run β a xs c)
    (m : Mark) (out : β ∉ m.labels) (hc : m.cycled c)
    (ha : Inj a) (hg : a m.g = m.g) (fg : moves m.g xs = 0)
    (ia : Inside m.rect (a m.a)) (id' : Inside m.rect (a m.d))
    (oa : moves m.a xs ≤ MD (a m.a) (c m.a))
    (od : moves m.d xs ≤ MD (a m.d) (c m.d))
    (nonneg : 0 ≤ m.rank (a m.b)) (budget : (moves m.b xs : Int) ≤ m.rank (a m.b) + 1) :
    False := by
  obtain ⟨na, nb, nd, ng⟩ := m.outside out
  obtain ⟨sa, sb, _⟩ := m.in3
  induction h with
  | nil =>
    rw [hc.2.1, m.rank_values.2.2.1] at nonneg
    omega
  | @cons a c t xs nt e tail ih =>
    by_cases zero : m.rank (a m.b) = 0
    · exact (Run.cons nt e tail).center_impossible m out hc ha hg fg ia id' oa od zero (by omega)
    have gt : m.g ≠ t := by
      intro eq
      simp [moves, eq] at fg
      omega
    have hg' : slide β t a m.g = m.g := by simp [slide, ng, gt, hg]
    have ha' := slide_inj ha nt
    simp [moves, gt] at fg
    obtain ⟨ia', oa'⟩ := m.opt_step na e tail ia (by rw [hc.1]; exact sb) oa
    obtain ⟨id'', od'⟩ := m.opt_step nd e tail id' (by rw [hc.2.2.1]; exact sa) od
    have next : 0 ≤ m.rank (slide β t a m.b) ∧
        (moves m.b xs : Int) ≤ m.rank (slide β t a m.b) + 1 := by
      by_cases bt : m.b = t
      · subst t
        have lip := m.lip e
        simp [slide, nb, moves] at budget ⊢
        omega
      · simp [slide, nb, bt, moves] at budget ⊢
        exact ⟨nonneg, budget⟩
    exact ih hc ha' hg' fg ia' id'' oa' od' next.1 next.2

-- 本区尚未访问时，空格必在区域外。
theorem Mark.blank_out (m : Mark) {β : Cell} {a : Arr} (ha : Inj a) (out : β ∉ m.labels)
    (init : ∀ i, i ∈ m.labels → a i = i) : a β ∉ m.labels := by
  intro mem
  have eq := ha _ _ (init _ mem)
  exact out (eq ▸ mem)

theorem Run.entry_cost {β t : Cell} {a c : Arr} {xs : List Cell}
    (e : Adj (a β) (a t)) (nt : t ≠ β) (tail : Run β (slide β t a) xs c)
    (m : Mark) (out : β ∉ m.labels) (hc : m.cycled c)
    (ha : Inj a) (init : ∀ i, i ∈ m.labels → a i = i) (tm : t ∈ m.labels) :
    MD (a t) (c t) + 2 ≤ moves t (t :: xs) := by
  have current := (m.cover (a t)).2 (by rwa [init t tm])
  have final : Inside m.rect (c t) := by
    obtain ⟨ab, bd, da, gg⟩ := hc
    rw [m.cover]
    simp [Mark.labels] at tm
    rcases tm with rfl | rfl | rfl | rfl <;> simp [Mark.labels, ab, bd, da, gg]
  have out' : ¬ Inside m.rect (a β) := fun z => m.blank_out ha out init ((m.cover _).1 z)
  have extra := exit_cost current final out' e
  have rest := tail.cost t nt
  simp [slide, nt] at rest
  simp [moves]
  omega

-- 首次接触时若从非入口进入，至少多付两步。
theorem Run.entry_gate {β t : Cell} {a c : Arr} {xs : List Cell}
    (e : Adj (a β) (a t)) (nt : t ≠ β) (tail : Run β (slide β t a) xs c)
    (m : Mark) (out : β ∉ m.labels) (hc : m.cycled c)
    (ha : Inj a) (init : ∀ i, i ∈ m.labels → a i = i) (tm : t ∈ m.labels)
    (cheap : bill m.labels (t :: xs) ≤ 6) : t = m.g := by
  have h := Run.cons nt e tail
  have extra := Run.entry_cost e nt tail m out hc ha init tm
  obtain ⟨na, nb, nd, ng⟩ := m.outside out
  obtain ⟨ga, gb, gd⟩ := m.gate_ne
  obtain ⟨ra, rb, rd, _⟩ := m.rank_values
  obtain ⟨sa, sb, sd⟩ := m.in3
  have ia := init m.a (by simp [Mark.labels])
  have ib := init m.b (by simp [Mark.labels])
  have id' := init m.d (by simp [Mark.labels])
  have hg := init m.g (by simp [Mark.labels])
  have da : MD (a m.a) (c m.a) = 1 := by rw [ia, hc.1, m.distances.1]
  have db : MD (a m.b) (c m.b) = 2 := by rw [ib, hc.2.1, m.distances.2.1]
  have dd : MD (a m.d) (c m.d) = 1 := by rw [id', hc.2.2.1, m.distances.2.2.1]
  have ba := h.cost m.a na
  have bb := h.cost m.b nb
  have bd := h.cost m.d nd
  have aa : Inside m.rect (a m.a) := by rw [ia]; exact sa
  have ab : Inside m.rect (a m.b) := by rw [ib]; exact sb
  have ad : Inside m.rect (a m.d) := by rw [id']; exact sd
  have ca : Inside m.rect (c m.a) := by rw [hc.1]; exact sb
  have cb : Inside m.rect (c m.b) := by rw [hc.2.1]; exact sd
  have cd : Inside m.rect (c m.d) := by rw [hc.2.2.1]; exact sa
  simp only [Mark.labels, bill] at cheap
  simp [Mark.labels] at tm
  rcases tm with rfl | rfl | rfl | rfl
  · have fg : moves m.g (m.a :: xs) = 0 := by omega
    have wrong := h.order m ha hg ng fg m.d m.b nd nb gd gb ad ab cd cb
      (by omega) (by omega) (by rw [id', ib, rd, rb]; decide)
    rw [hc.2.2.1, hc.2.1, ra, rd] at wrong
    omega
  · have fg : moves m.g (m.b :: xs) = 0 := by omega
    have cost : moves m.b (m.b :: xs) ≤ 4 := by omega
    have out' : ¬ Inside m.rect (a β) := fun z => m.blank_out ha out init ((m.cover _).1 z)
    have be := m.b_exit (by rwa [ib] at e) out'
    have hg' : slide β m.b a m.g = m.g := by simp [slide, ng, Ne.symm gb, hg]
    obtain ⟨ia', oa'⟩ := m.opt_step na e tail aa ca (by omega)
    obtain ⟨id'', od'⟩ := m.opt_step nd e tail ad cd (by omega)
    simp [moves, Ne.symm gb] at fg cost
    have rank' : m.rank (slide β m.b a m.b) = 2 := by simp [slide, nb, be]
    exact False.elim (tail.outer_impossible m out hc (slide_inj ha nt) hg' fg ia' id''
      oa' od' (by omega) (by omega))
  · have fg : moves m.g (m.d :: xs) = 0 := by omega
    have wrong := h.order m ha hg ng fg m.a m.b na nb ga gb aa ab ca cb
      (by omega) (by omega) (by rw [ia, ib, ra, rb]; decide)
    rw [hc.1, hc.2.1, rb, rd] at wrong
    omega
  · rfl

-- FirstIn s g ys 表示 ys 中第一个属于 s 的坐标存在且等于 g。
def FirstIn (s : List Cell) (g : Cell) : List Cell → Prop
| [] => False
| p :: ys => if p ∈ s then p = g else FirstIn s g ys

theorem first_here (s : List Cell) {β g : Cell} {a : Arr} {xs : List Cell}
    (eq : a β = g) (mem : g ∈ s) : FirstIn s g (visits β a xs) := by
  cases xs <;> simp [FirstIn, visits, eq, mem]

theorem Run.gate_first_of {β : Cell} {a c : Arr} {xs : List Cell} (h : Run β a xs c)
    (m : Mark) (out : β ∉ m.labels) (hc : m.cycled c)
    (ha : Inj a) (init : ∀ i, i ∈ m.labels → a i = i)
    (cheap : bill m.labels xs ≤ 6) : FirstIn m.labels m.g (visits β a xs) := by
  induction h with
  | nil =>
    have eq := (init _ (show m.a ∈ m.labels by simp [Mark.labels])).symm.trans hc.1
    obtain ⟨ra, rb, _⟩ := m.rank_values
    rw [eq] at ra
    omega
  | @cons a c t xs nt e tail ih =>
    have miss := m.blank_out ha out init
    rw [visits, FirstIn, if_neg miss]
    by_cases tm : t ∈ m.labels
    · have tg := Run.entry_gate e nt tail m out hc ha init tm cheap
      exact first_here _ (by simp [slide, init _ tm] ; exact tg) (tg ▸ tm)
    · have init' : ∀ i, i ∈ m.labels → slide β t a i = i := by
        intro i mi
        have ni : i ≠ β := fun h' => out (h' ▸ mi)
        have it : i ≠ t := fun h' => tm (h' ▸ mi)
        simp [slide, ni, it, init _ mi]
      have cheap' : bill m.labels xs ≤ 6 := by
        obtain ⟨ta, tb, td, tg⟩ := m.outside tm
        simpa [Mark.labels, bill, moves, ta, tb, td, tg] using cheap
      exact ih hc (slide_inj ha nt) init' cheap'

theorem Run.gate_first {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (m : Mark) (out : β ∉ m.labels) (hc : m.cycled c)
    (cheap : bill m.labels xs ≤ 6) : FirstIn m.labels m.g (visits β id xs) :=
  h.gate_first_of m out hc (fun _ _ eq => eq) (fun _ _ => rfl) cheap

-- 每枚数字块的棋盘染色奇偶只在它自身滑动时翻转。
def color (p : Cell) : Int := p.1 + p.2

theorem Run.parity {β : Cell} {a c : Arr} {xs : List Cell} (h : Run β a xs c)
    (i : Cell) (ni : i ≠ β) :
    (color (a i) + (moves i xs : Int)) % 2 = color (c i) % 2 := by
  induction h with
  | nil => simp [moves]
  | @cons a _c t xs _nt e _tail ih =>
    by_cases it : i = t
    · subst t
      simp [color, moves, slide, ni] at ih ⊢
      unfold Adj at e
      omega
    · simpa [moves, slide, ni, it] using ih

theorem Run.even_four {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (m : Mark) (out : β ∉ m.labels) (hc : m.cycled c) : bill m.labels xs % 2 = 0 := by
  obtain ⟨na, nb, nd, ng⟩ := m.outside out
  have aa := h.parity m.a na
  have ab := h.parity m.b nb
  have ad := h.parity m.d nd
  have ag := h.parity m.g ng
  simp only [id, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, Mark.labels, bill] at aa ab ad ag ⊢
  omega

theorem Run.bad_eight {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (m : Mark) (out : β ∉ m.labels) (hc : m.cycled c)
    (bad : ¬ FirstIn m.labels m.g (visits β id xs)) : 8 ≤ bill m.labels xs := by
  have n : ¬ bill m.labels xs ≤ 6 := fun bound => bad (h.gate_first m out hc bound)
  have even := h.even_four m out hc
  omega

#print axioms Run.gate_first
#print axioms Run.bad_eight

-- flagged 只需标出确定首入错误的那些方块，无须包含所有错误。
def flaggedCount (flagged : Mark → Bool) : List Mark → Nat
| [] => 0
| m :: ms => (if flagged m then 1 else 0) + flaggedCount flagged ms

theorem Run.sixes_extra {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (ms : List Mark) (ok : ∀ m, m ∈ ms → β ∉ m.labels ∧ m.cycled c)
    (flagged : Mark → Bool)
    (bad : ∀ m, m ∈ ms → flagged m = true → ¬ FirstIn m.labels m.g (visits β id xs)) :
    6 * ms.length + 2 * flaggedCount flagged ms ≤ bill (coverList ms) xs := by
  induction ms with
  | nil => simp [coverList, bill, flaggedCount]
  | cons m ms ih =>
    obtain ⟨out, cyc⟩ := ok m (by simp)
    have rest := ih (fun j mj => ok j (by simp [mj])) (fun j mj => bad j (by simp [mj]))
    rw [coverList, bill_append, List.length_cons, flaggedCount]
    by_cases fm : flagged m = true
    · rw [if_pos fm]
      have head := h.bad_eight m out cyc (bad m (by simp) fm)
      omega
    · rw [if_neg fm]
      have head := h.six m out cyc
      omega

theorem Run.total_extra {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (r : Mark) (ms : List Mark) (f : List Cell)
    (root : β = r.g) (rcyc : r.cycled c)
    (ok : ∀ m, m ∈ ms → β ∉ m.labels ∧ m.cycled c)
    (external : ∀ i, i ∈ f → i ≠ β ∧ c i = i ∧ i ∈ visits β id xs)
    (disjoint : Unique (r.support ++ coverList ms ++ f))
    (flagged : Mark → Bool)
    (bad : ∀ m, m ∈ ms → flagged m = true → ¬ FirstIn m.labels m.g (visits β id xs)) :
    4 + 6 * ms.length + 2 * f.length + 2 * flaggedCount flagged ms ≤ xs.length := by
  have a := h.root_four r root rcyc
  have b := h.sixes_extra ms ok flagged bad
  have d := h.outside_pairs f external
  have upper := bill_le_length _ xs disjoint
  rw [bill_append, bill_append] at upper
  omega

#print axioms Run.total_extra

end TileCharge
