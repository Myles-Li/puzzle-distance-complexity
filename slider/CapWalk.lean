-- SPDX-License-Identifier: MIT
import EndCap

/-!
端头费与全盘费用合成。目标角在矩形外，所有矩形均为四格块。
把已经用于根区或交口的外格 paid 与可给端头使用的外格 f 分开。
-/
namespace Physical
open TileCharge

variable {k : Nat} {β p r : Pos k} {A B : Board k} {qs : List (Pos k)} {u n : Mark}

theorem Walk.opening (h : Walk β A p qs B r) : A p = β := by
  cases h with
  | stop hole => exact hole
  | step hole => exact hole

theorem Walk.upper_board (h : Walk β B β qs id β) {c : Arr}
    (mirror : Mirrors B c)
    (vis : visits (emb β) id (names B β qs).reverse = ((β :: qs).map emb).reverse) :
    c (emb β) = emb β ∧ TopRow (emb β) id (names B β qs).reverse := by
  constructor
  · have eq := mirror β
    rwa [h.opening] at eq
  intro x hx
  rw [vis,mem_rev] at hx
  obtain ⟨i,_,eq⟩ := List.mem_map.mp hx
  subst x
  simp [emb]
  omega

def Chargeable (β : Pos k) (B : Board k) (vis s : List Cell) :=
  ∀ i, i ∈ s → i ≠ emb β ∧ Contains B i i ∧ i ∈ vis

theorem Chargeable.cost {s : List Cell} (ext : Chargeable β B ((β :: qs).map emb) s)
    {xs : List Cell} {c : Arr} (run : Run (emb β) id xs c) (mirror : Mirrors B c)
    (vis : visits (emb β) id xs = ((β :: qs).map emb).reverse) :
    2 * s.length ≤ bill s xs := by
  apply run.outside_pairs
  intro i hi
  obtain ⟨neq,loc,hit⟩ := ext i hi
  exact ⟨neq,mirror.ends loc,by rw [vis,mem_rev]; exact hit⟩

-- 第一项为 U、N 合计基费，随后依次为普通块、根区与交口、其余错门、端头新增费。
theorem Walk.cap_total (h : Walk β B β qs id β) (cap : TopCap u n)
    (ou : emb β ∉ u.labels) (onb : emb β ∉ n.labels) (start : emb β ≠ leftStar u)
    (cu : Square B u) (cn : Square B n) (ms : List Mark) (paid f : List Cell)
    (squares : ∀ m, m ∈ ms → emb β ∉ m.labels ∧ Square B m)
    (root : Chargeable β B ((β :: qs).map emb) paid)
    (free : Chargeable β B ((β :: qs).map emb) f)
    (fr : FreeRim u n ((β :: qs).map emb) f)
    (disjoint : Unique (u.labels ++ n.labels ++ coverList ms ++ paid ++ f))
    (flagged : Mark → Bool)
    (wrong : ∀ m, m ∈ ms → flagged m = true →
        ¬ FirstIn m.labels m.g ((β :: qs).map emb).reverse) :
    12 + 6 * ms.length + 2 * paid.length + 2 * flaggedCount flagged ms + 4 ≤ qs.length := by
  obtain ⟨c,run,mirror,vis⟩ := h.from_solved
  obtain ⟨corner,top⟩ := h.upper_board mirror vis
  have localCost := run.cap_units cap ou onb (by rwa [corner]) (mirror.square cu)
    (mirror.square cn) start top (f := f) (by rw [vis]; exact fr.rev)
  have rest := run.sixes_extra ms
    (fun m hm => ⟨(squares m hm).1,mirror.square (squares m hm).2⟩) flagged
    (by rw [vis]; exact wrong)
  have anchors := root.cost run mirror vis
  have spare := free.cost run mirror vis
  have all := bill_le_length _ (names B β qs).reverse disjoint
  rw [bill_append,bill_append,bill_append,bill_append,List.length_reverse,length_names] at all
  omega

#print axioms Walk.upper_board
#print axioms Walk.cap_total


-- 逐步拼接的两段以同一盘、同一空格位置衔接。
theorem Walk.join (left : Walk β A p qs B r) {C : Board k} {z : Pos k} {ys : List (Pos k)}
    (right : Walk β B r ys C z) : Walk β A p (qs ++ ys) C z := by
  induction left with
  | stop => exact right
  | step hole edge _ ih => exact .step hole edge (ih right)

theorem Walk.last_cell (h : Walk β A p qs B r) : ∃ xs, p :: qs = xs ++ [r] := by
  induction h with
  | stop => exact ⟨[],rfl⟩
  | @step _ _ p _ _ _ _ _ _ ih =>
    obtain ⟨xs,eq⟩ := ih
    exact ⟨p :: xs,by rw [eq]; rfl⟩

theorem front_visit {α : Type} {p d : α} {xs ys tail : List α}
    (eq : p :: d :: tail = xs ++ ys) (long : 2 ≤ xs.length) : d ∈ xs := by
  cases xs with
  | nil => simp at long
  | cons a xs =>
    cases xs with
    | nil => simp at long
    | cons b rest =>
      simp at eq
      exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl eq.2.1)))

theorem concat_member {α : Type} (a : α) (l r : List α) : a ∈ l ++ r ↔ a ∈ l ∨ a ∈ r := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih,or_assoc]

theorem rev_member {α : Type} (a : α) (s : List α) : a ∈ s.reverse ↔ a ∈ s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [List.reverse_cons, concat_member, ih]
    simp [Or.comm]

theorem Walk.drop_prefix {C : Board k} {z : Pos k} {part : List (Pos k)}
    (before : Walk β A p part C z) (last : List (Pos k)) :
    ∃ tail, p :: (part ++ last) = tail ++ (z :: last) := by
  obtain ⟨xs,eq⟩ := before.last_cell
  refine ⟨xs,?_⟩
  change (p :: part) ++ last = _
  rw [eq,List.append_assoc]
  rfl

-- 参考路的第一次和最后一次过角都经过 d。若所有更短路均不能到 d，
-- 则任意真连续子路在同一对端点间均无更短替代。
theorem Walk.all_proper {d : Pos k} {head tail : List (Pos k)}
    (first : qs = d :: head) (last : (p :: qs).reverse = r :: d :: tail)
    (avoid : ∀ alt, Walk β A p alt B r → alt.length < qs.length → d ∉ p :: alt)
    {x y : Pos k} {C D : Board k} {pre mid post : List (Pos k)}
    (split : qs = (pre ++ mid) ++ post)
    (left : Walk β A p pre C x) (center : Walk β C x mid D y)
    (right : Walk β D y post B r) (proper : mid.length < qs.length)
    {other : List (Pos k)} (new : Walk β C x other D y) :
    mid.length ≤ other.length := by
  by_cases ok : mid.length ≤ other.length
  · exact ok
  have shorter := (left.join new).join right
  have less : ((pre ++ other) ++ post).length < qs.length := by
    rw [split]
    simp only [List.length_append]
    omega
  have no := avoid _ shorter less
  by_cases nonempty : 0 < pre.length
  · have eq : p :: d :: head = (p :: pre) ++ (mid ++ post) := by
      rw [← first,split,List.append_assoc]
      rfl
    have hit := front_visit eq (by simp; omega)
    apply False.elim
    apply no
    rw [List.append_assoc]
    change d ∈ (p :: pre) ++ _
    exact (concat_member _ _ _).mpr (.inl hit)
  have suffix : 0 < post.length := by
    rw [split] at proper
    simp only [List.length_append] at proper
    omega
  obtain ⟨piece,eq⟩ := (left.join center).drop_prefix post
  rw [split,eq,List.reverse_append] at last
  have hit := front_visit last.symm (by rw [List.length_reverse,List.length_cons]; omega)
  have marked : d ∈ y :: post := (rev_member _ _).mp hit
  obtain ⟨leftover,eq'⟩ := (left.join new).drop_prefix post
  apply False.elim
  apply no
  rw [eq']
  exact (concat_member _ _ _).mpr (.inr marked)

#print axioms Walk.all_proper

end Physical
