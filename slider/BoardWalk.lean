-- SPDX-License-Identifier: MIT
import GateSix
import RectCharge

/-!
把给定的有限盘和空格坐标串直接送进逐块计费。
每个位置存放一个标签。标签用该数字块的目标格命名，故标准盘是 id。
目标角 β 存的标签 β 就是空格。证明允许任意 β，特别包括右下角。
-/
namespace Physical
open TileCharge

abbrev Pos (n : Nat) := Fin n × Fin n
abbrev Board (n : Nat) := Pos n → Pos n

variable {n : Nat}

def emb (i : Pos n) : Cell := ((i.1.val : Int), (i.2.val : Int))

def trade (A : Board n) (p q i : Pos n) : Pos n :=
  if i = p then A q else if i = q then A p else A i

theorem trade_back (A : Board n) (p q : Pos n) :
    trade (trade A p q) q p = A := by
  funext i
  by_cases e : p = q
  · subst q
    simp [trade]
    split <;> simp_all
  by_cases ip : i = p
  · subst i
    simp [trade, e, Ne.symm e]
  by_cases iq : i = q
  · subst i
    simp [trade, e, Ne.symm e]
  simp [trade, ip, iq]

theorem apart {p q : Pos n} (e : Adj (emb p) (emb q)) : q ≠ p := by
  intro eq
  subst q
  unfold Adj at e
  omega

theorem other_way {p q : Pos n} (e : Adj (emb p) (emb q)) : Adj (emb q) (emb p) := by
  unfold Adj at *
  omega

theorem emb_inj {p q : Pos n} (he : emb p = emb q) : p = q := by
  rcases p with ⟨⟨p, hp⟩, ⟨r, hr⟩⟩
  rcases q with ⟨⟨q, hq⟩, ⟨s, hs⟩⟩
  simp [emb] at he
  have ep : p = q := by omega
  have er : r = s := by omega
  subst q s
  rfl

-- 坐标串不包括初始空格，最后一个参数给出终点空格。
inductive Walk (β : Pos n) : Board n → Pos n → List (Pos n) → Board n → Pos n → Prop
| stop {A : Board n} {p : Pos n} (hole : A p = β) : Walk β A p [] A p
| step {A B : Board n} {p q r : Pos n} {qs : List (Pos n)}
    (hole : A p = β) (e : Adj (emb p) (emb q))
    (next : Walk β (trade A p q) q qs B r) : Walk β A p (q :: qs) B r

def names (A : Board n) (p : Pos n) : List (Pos n) → List Cell
| [] => []
| q :: qs => emb (A q) :: names (trade A p q) q qs

theorem length_names (A : Board n) (p : Pos n) (qs : List (Pos n)) :
    (names A p qs).length = qs.length := by
  induction qs generalizing A p with
  | nil => rfl
  | cons q qs ih => simp [names, ih]

def Mirrors (A : Board n) (a : Arr) := ∀ i, a (emb (A i)) = emb i

theorem Mirrors.unique {A : Board n} {a : Arr} (h : Mirrors A a) {p q : Pos n}
    (eq : emb (A p) = emb (A q)) : p = q := by
  apply emb_inj
  exact (h p).symm.trans ((congrArg a eq).trans (h q))

theorem Mirrors.trade {A : Board n} {a : Arr} {p q β : Pos n}
    (h : Mirrors A a) (hole : A p = β) (ne : q ≠ p) :
    Mirrors (trade A p q) (slide (emb β) (emb (A q)) a) := by
  subst β
  intro i
  have nq : emb (A q) ≠ emb (A p) := fun eq => ne (h.unique eq)
  by_cases ip : i = p
  · subst i
    simp [Physical.trade, slide, nq, h p]
  by_cases iq : i = q
  · subst i
    simp [Physical.trade, slide, ne, h q]
  have np : emb (A i) ≠ emb (A p) := fun eq => ip (h.unique eq)
  have nq' : emb (A i) ≠ emb (A q) := fun eq => iq (h.unique eq)
  simp [Physical.trade, ip, iq, slide, np, nq', h i]

theorem Walk.transfer {β p r : Pos n} {A B : Board n} {qs : List (Pos n)}
    (h : Walk β A p qs B r) {a : Arr} (mirror : Mirrors A a) :
    ∃ c : Arr, Run (emb β) a (names A p qs) c ∧ Mirrors B c ∧
      visits (emb β) a (names A p qs) = (p :: qs).map emb := by
  induction h generalizing a with
  | @stop A p hole =>
    exact ⟨a, .nil a, mirror, by simp [names, visits, ← hole, mirror p]⟩
  | @step A B p q _ qs hole e _ ih =>
    have tq : emb (A q) ≠ emb β := by
      rw [← hole]
      exact fun eq => apart e (mirror.unique eq)
    have ep : a (emb β) = emb p := by rw [← hole, mirror p]
    obtain ⟨c, path, final, vis⟩ := ih (mirror.trade hole (apart e))
    refine ⟨c, ?_, final, ?_⟩
    · exact .cons tq (by rw [ep, mirror q]; exact e) path
    · rw [names, visits, ep, vis]
      rfl

theorem Walk.snoc {β p r : Pos n} {A B : Board n} {qs : List (Pos n)}
    (h : Walk β A p qs B r) (z : Pos n) (e : Adj (emb r) (emb z)) :
    Walk β A p (qs ++ [z]) (trade B r z) z ∧
    names A p (qs ++ [z]) = names A p qs ++ [emb (B z)] := by
  induction h with
  | stop hole =>
    exact ⟨.step hole e (.stop (by simp [trade, apart e, hole])), rfl⟩
  | step hole ed _ ih =>
    obtain ⟨path, hN⟩ := ih e
    exact ⟨.step hole ed path, by simp [names, hN]⟩

theorem Walk.reverse {β p r : Pos n} {A B : Board n} {qs : List (Pos n)}
    (h : Walk β A p qs B r) :
    ∃ rs, Walk β B r rs A p ∧ r :: rs = (p :: qs).reverse ∧
      names B r rs = (names A p qs).reverse := by
  induction h with
  | stop hole => exact ⟨[], .stop hole, rfl, rfl⟩
  | @step A B p q r qs _ e _ ih =>
    obtain ⟨rs, rev, hv, hn⟩ := ih
    obtain ⟨back, label⟩ := rev.snoc p (other_way e)
    rw [trade_back] at back
    refine ⟨rs ++ [p], back, ?_, ?_⟩
    · rw [List.reverse_cons, ← hv]
      rfl
    · rw [label, hn, names, List.reverse_cons]
      simp [trade]

theorem Walk.changed {β p r i : Pos n} {A B : Board n} {qs : List (Pos n)}
    (h : Walk β A p qs B r) (hi : B i ≠ A i) : i ∈ p :: qs := by
  induction h with
  | stop _ => exact False.elim (hi rfl)
  | @step A B p q _ qs _ _ _ ih =>
    by_cases ip : i = p
    · exact List.mem_cons.mpr (Or.inl ip)
    by_cases iq : i = q
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl iq)))
    apply List.mem_cons.mpr
    exact Or.inr (ih (by simpa [trade, ip, iq] using hi))

-- 下列终局条件仅在实际有限盘上读取，不引入抽象的牌位函数作前提。
def Contains (B : Board n) (src dst : Cell) :=
  ∃ i, emb i = dst ∧ emb (B i) = src

def Square (B : Board n) (m : Mark) :=
  Contains B m.a m.b ∧ Contains B m.b m.d ∧ Contains B m.d m.a ∧ Contains B m.g m.g

def Chain (B : Board n) (g p : Cell) : Cell → List Cell → Prop
| i, [] => Adj i g ∧ i ≠ p ∧ Contains B i p
| i, j :: s => Adj i j ∧ Contains B i j ∧ Chain B g p j s

def Rectangle (B : Board n) (r : Ring) :=
  Unique r.labels ∧ (∀ i, Inside r.rect i ↔ i ∈ r.labels) ∧
    Contains B r.g r.g ∧ Adj r.p r.g ∧ Chain B r.g r.p r.p r.tail

theorem Mirrors.ends {B : Board n} {c : Arr} (h : Mirrors B c) {i j : Cell}
    (loc : Contains B i j) : c i = j := by
  obtain ⟨u, eu, ev⟩ := loc
  rw [← eu, ← ev, h u]

theorem Mirrors.square {B : Board n} {c : Arr} (h : Mirrors B c) {m : Mark}
    (s : Square B m) : m.cycled c := by
  obtain ⟨ab,bd,da,gg⟩ := s
  exact ⟨h.ends ab, h.ends bd, h.ends da, h.ends gg⟩

theorem Mirrors.chain {B : Board n} {c : Arr} (h : Mirrors B c) {g p i : Cell}
    {s : List Cell} (loc : Chain B g p i s) : Follow c g p i s := by
  induction s generalizing i with
  | nil =>
    rw [Chain] at loc
    exact ⟨loc.1, loc.2.1, h.ends loc.2.2⟩
  | cons j s ih =>
    rw [Chain] at loc
    exact ⟨loc.1, h.ends loc.2.1, ih loc.2.2⟩

theorem Mirrors.rectangle {B : Board n} {c : Arr} (h : Mirrors B c) {r : Ring}
    (s : Rectangle B r) : r.cycled c := by
  obtain ⟨uniq, cover, gate, adj, f⟩ := s
  exact ⟨uniq, cover, h.ends gate, adj, h.chain f⟩

theorem moves_cat (i : Cell) (s t : List Cell) : moves i (s ++ t) = moves i s + moves i t := by
  induction s with
  | nil => simp [moves]
  | cons j s ih => simp [moves, ih, Nat.add_assoc]

theorem moves_rev (i : Cell) (s : List Cell) : moves i s.reverse = moves i s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    rw [List.reverse_cons, moves_cat, ih, moves, moves, moves]
    omega

theorem bill_rev (s t : List Cell) : bill s t.reverse = bill s t := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [bill, ih, moves_rev]

theorem mem_rev (i : Cell) (s : List Cell) : i ∈ s.reverse ↔ i ∈ s := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    rw [List.reverse_cons, append_mem, ih]
    simp [Or.comm]


-- 从初盘 B 求解时，从终点往回读空格轨迹。标签串恰好整串倒置。
theorem Walk.from_solved {β p : Pos n} {B : Board n} {qs : List (Pos n)}
    (h : Walk β B p qs id β) :
    ∃ c, Run (emb β) id (names B p qs).reverse c ∧ Mirrors B c ∧
      visits (emb β) id (names B p qs).reverse = ((p :: qs).map emb).reverse := by
  obtain ⟨rs, rev, hv, hn⟩ := h.reverse
  obtain ⟨c, run, ok, visit⟩ := rev.transfer (a := id) (fun _ => rfl)
  rw [hn] at run visit
  rw [hv, ← List.reverse_map] at visit
  exact ⟨c, run, ok, visit⟩

theorem Walk.bad_eight {β p : Pos n} {B : Board n} {qs : List (Pos n)}
    (h : Walk β B p qs id β) (m : Mark) (out : emb β ∉ m.labels) (hc : Square B m)
    (bad : ¬ FirstIn m.labels m.g ((p :: qs).map emb).reverse) :
    8 ≤ bill m.labels (names B p qs) := by
  obtain ⟨c,run,hc',hv⟩ := h.from_solved
  have cost := run.bad_eight m out (hc'.square hc) (by rwa [hv])
  rwa [bill_rev] at cost

-- 一次性合并方块、一般矩形、受访外格和门额外费。f 可取全部受访外格，也可取任意子集。
def base (ms : List Mark) (rs : List Ring) :=
  4 + 6 * ms.length + areas rs + 2 * rs.length

structure Layout (β : Pos n) (B : Board n) (r : Mark) (ms : List Mark)
    (rs : List Ring) (f : List Cell) : Prop where
  root : emb β = r.g
  start : Square B r
  squares : ∀ m, m ∈ ms → emb β ∉ m.labels ∧ Square B m
  rings : ∀ t, t ∈ rs → emb β ∉ t.labels ∧ Rectangle B t
  fixed : ∀ i, i ∈ f → i ≠ emb β ∧ Contains B i i
  distinct : Unique (r.support ++ coverList ms ++ ringLabels rs ++ f)

theorem Walk.charge {β p : Pos n} {B : Board n} {qs : List (Pos n)}
    (h : Walk β B p qs id β) {r : Mark} {ms : List Mark} {rs : List Ring} {f : List Cell}
    (lay : Layout β B r ms rs f) (seen : ∀ i, i ∈ f → i ∈ (p :: qs).map emb)
    (flagged : Mark → Bool)
    (bad : ∀ m, m ∈ ms → flagged m = true → ¬ FirstIn m.labels m.g ((p :: qs).map emb).reverse) :
    base ms rs + 2 * f.length + 2 * flaggedCount flagged ms ≤ qs.length := by
  obtain ⟨c,run,hc,hv⟩ := h.from_solved
  have one := run.root_four r lay.root (hc.square lay.start)
  have two := run.sixes_extra ms
    (fun m hm => ⟨(lay.squares m hm).1, hc.square (lay.squares m hm).2⟩) flagged
    (by rw [hv]; exact bad)
  have three := run.ring_sum rs
    (fun t ht => ⟨(lay.rings t ht).1, hc.rectangle (lay.rings t ht).2⟩)
  have four := run.outside_pairs f
    (fun i hi => ⟨(lay.fixed i hi).1, hc.ends (lay.fixed i hi).2, by rw [hv, mem_rev]; exact seen i hi⟩)
  have all := bill_le_length _ (names B p qs).reverse lay.distinct
  rw [bill_append, bill_append, bill_append, List.length_reverse, length_names] at all
  unfold base
  omega

#print axioms Walk.transfer
#print axioms Walk.changed
#print axioms Walk.reverse
#print axioms Walk.from_solved
#print axioms Walk.bad_eight
#print axioms Walk.charge

end Physical
