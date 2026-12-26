-- SPDX-License-Identifier: MIT
-- 真实棋盘上的上界。沿用计费侧的 Pos、Board、trade、Walk、Square。
import Upper

namespace Upper
open TileCharge Physical
variable {n : Nat}

def On (n : Nat) (i : Cell) : Prop := ∃ p : Pos n, emb p = i

theorem on_iff {i : Cell} :
    On n i ↔ 0 ≤ i.1 ∧ i.1 < n ∧ 0 ≤ i.2 ∧ i.2 < n := by
  constructor
  · rintro ⟨p,rfl⟩
    simp only [emb]
    omega
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    have ex : (i.1.toNat : Int) = i.1 := Int.toNat_of_nonneg h₁
    have ey : (i.2.toNat : Int) = i.2 := Int.toNat_of_nonneg h₃
    exact ⟨(⟨i.1.toNat,by omega⟩,⟨i.2.toNat,by omega⟩), by
      apply Prod.ext <;> simp only [emb] <;> omega⟩

-- 非法输入用 β 作缺省值。后续证明每次调用都能精确还原原坐标。
def index (β : Pos n) (i : Cell) : Pos n :=
  if h : i.1.toNat < n ∧ i.2.toNat < n
  then (⟨i.1.toNat,h.1⟩,⟨i.2.toNat,h.2⟩)
  else β

@[simp] theorem index_emb (β i : Pos n) : index β (emb i) = i := by
  rcases i with ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  simp [index,emb,hu,hv]

theorem emb_index (β : Pos n) {i : Cell} (h : On n i) : emb (index β i) = i := by
  rcases h with ⟨p,rfl⟩
  exact congrArg emb (index_emb β p)

def route (β : Pos n) (p : Weave.Word Cell) : List (Pos n) := p.map fun e => index β e.2

def Fits (n : Nat) (p : Weave.Word Cell) : Prop := ∀ e ∈ p, On n e.2

-- 任意有限盘 A 若逐格对应整数坐标下的逆像 f，换两格后仍逐格对应。
theorem trade_emb {A : Board n} {f : Cell → Cell}
    (corr : ∀ i, emb (A i) = f (emb i)) (p q i : Pos n) :
    emb (trade A p q i) = f (Weave.exchange (emb p) (emb q) (emb i)) := by
  by_cases a : i = p
  · subst i
    simp [trade,Weave.exchange,corr]
  have ne : emb i ≠ emb p := fun h => a (emb_inj h)
  by_cases b : i = q
  · subst i
    simp [trade,Weave.exchange,corr,a,ne]
  have neq : emb i ≠ emb q := fun h => b (emb_inj h)
  simp [trade,Weave.exchange,corr,a,b,ne,neq]

theorem play {β : Pos n} {a b : Cell} {p : Weave.Word Cell}
    (w : Weave.Walk Adj a b p) (here : On n a) (fit : Fits n p)
    {A : Board n} {f : Cell → Cell} (corr : ∀ i, emb (A i) = f (emb i))
    (hole : A (index β a) = β) :
    ∃ B : Board n, Walk β A (index β a) (route β p) B (index β b) ∧
      ∀ i, emb (B i) = f (Weave.pull p (emb i)) := by
  induction w generalizing A f with
  | nil => exact ⟨A,.stop hole,corr⟩
  | @cons a c b ps e _ ih =>
    have next : On n c := fit (a,c) (by simp)
    have edge : Adj (emb (index β a)) (emb (index β c)) := by
      rwa [emb_index β here,emb_index β next]
    have hstep : ∀ i, emb (trade A (index β a) (index β c) i) =
        f (Weave.exchange a c (emb i)) := by
      intro i
      rw [trade_emb corr,emb_index β here,emb_index β next]
    have hblank : trade A (index β a) (index β c) (index β c) = β := by
      simp [trade,apart edge,hole]
    obtain ⟨B,leg,done⟩ := ih next (fun d hd => fit d (List.mem_cons.mpr (.inr hd)))
      (f := fun i => f (Weave.exchange a c i)) hstep hblank
    exact ⟨B,.step hole edge leg,done⟩

theorem route_visits (β : Pos n) {p : Weave.Word Cell} (h : Fits n p) (c : Cell) :
    c ∈ (route β p).map emb ↔ Tree.Hit c p := by
  constructor
  · intro hc
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact ⟨e,he,emb_index β (h e he)⟩
  · rintro ⟨e,he,rfl⟩
    exact List.mem_map.mpr ⟨index β e.2,List.mem_map.mpr ⟨e,he,rfl⟩,emb_index β (h e he)⟩

namespace Tree

def Within (t : Tree) (n : Nat) := ∀ i, t.Has i → On n i

-- 棋盘由块的三循环直接给出，完全不依赖连接树用过哪些外格。
def board (t : Tree) (β : Pos n) : Board n := fun i => index β (t.plan (emb i))

def forward (t : Tree) (β : Pos n) := route β t.word
def rest {α : Type} : List α → List α
  | [] => []
  | _ :: q => q
def solution (t : Tree) (β : Pos n) := rest (β :: t.forward β).reverse

theorem board_ext {t u : Tree} (β : Pos n) (g : t.Good) (f : u.Good)
    (same : ∀ m, m ∈ t.marks ↔ m ∈ u.marks) : t.board β = u.board β := by
  funext i
  rw [board,board,plan_ext g f same]

theorem forward_fits {t : Tree} (g : t.Good) (win : t.Within n) : Fits n t.word := by
  intro e he
  exact win _ ((compile g).inside _ he).2

theorem generate {t : Tree} {β : Pos n} (g : t.Good) (win : t.Within n)
    (r : t.root = emb β) :
    Walk β id β (t.forward β) (t.board β) β ∧
      ∀ i, emb (t.board β i) = t.plan (emb i) := by
  have c := compile g
  have eq : index β t.root = β := by rw [r,index_emb]
  obtain ⟨B,w,done⟩ := play c.runs (win _ t.root_in) (forward_fits g win)
    (β := β) (A := id) (f := id) (fun _ => rfl) eq
  have e (i : Pos n) : emb (B i) = t.plan (emb i) :=
    (done i).trans ((Weave.exact_tree c.1).2.1 _)
  have eb : t.board β = B := by
    funext i
    rw [board,← e,index_emb]
  rw [eb]
  rw [eq] at w
  exact ⟨w,e⟩

theorem solve {t : Tree} {β : Pos n} (g : t.Good) (win : t.Within n)
    (r : t.root = emb β) :
    Walk β (t.board β) β (t.solution β) id β ∧
      β :: t.solution β = (β :: t.forward β).reverse ∧
      (t.solution β).length + 2 = 6*t.marks.length + 2*t.dots.length := by
  obtain ⟨rs,w,eq,_⟩ := (generate g win r).1.reverse
  have h : t.solution β = rs := by rw [solution,← eq,rest]
  rw [h]
  have le := congrArg List.length eq
  simp [forward,route] at le
  exact ⟨w,eq, by rw [le,cost g]⟩

theorem visited {t : Tree} {β : Pos n} (g : t.Good) (win : t.Within n)
    (r : t.root = emb β) (c : Cell) :
    (c ∈ (β :: t.forward β).map emb ↔ t.Has c) ∧
    (c ∈ (β :: t.solution β).map emb ↔ t.Has c) := by
  have vis : c ∈ (β :: t.forward β).map emb ↔ t.Has c := by
    rw [List.map_cons,List.mem_cons,forward,route_visits β (forward_fits g win),
      (compile g).2,r]
  exact ⟨vis,by rw [(solve g win r).2.1,← List.reverse_map,mem_rev,vis]⟩

theorem fixed {t : Tree} (β : Pos n) (c : Cell) (hc : On n c)
    (out : ∀ m, m ∈ t.marks → c ∉ m.support) : Contains (t.board β) c c := by
  exact ⟨index β c,emb_index β hc,by rw [board,emb_index β hc,stable out,emb_index β hc]⟩

theorem square {t : Tree} (β : Pos n) (g : t.Good) (win : t.Within n)
    {m : Mark} (hm : m ∈ t.marks) : Square (t.board β) m := by
  have h (c : Cell) (hc : c ∈ m.labels) : On n c := win _ (has_mark hm hc)
  have a := h m.a (by simp [Mark.labels])
  have b := h m.b (by simp [Mark.labels])
  have d := h m.d (by simp [Mark.labels])
  have j := h m.g (by simp [Mark.labels])
  have loc (u v : Cell) (x : On n u) (y : On n v) (eq : t.plan v = u) :
      Contains (t.board β) u v := by
    exact ⟨index β v,emb_index β y, by rw [board,emb_index β y,eq,emb_index β x]⟩
  obtain ⟨p,q,r,s⟩ := square_map g m hm
  exact ⟨loc _ _ a b p,loc _ _ b d q,loc _ _ d a r,loc _ _ j j s⟩

-- 证明整盘为双射，未使用任何预先给出的可解性条件。
theorem bijective {t : Tree} {β : Pos n} (g : t.Good) (win : t.Within n)
    (r : t.root = emb β) :
    (∀ i j, t.board β i = t.board β j → i = j) ∧
    (∀ i, ∃ j, t.board β j = i) := by
  obtain ⟨_,_,mir,_⟩ := (generate g win r).1.transfer (a := id) (fun _ => rfl)
  refine ⟨fun _ _ eq => mir.unique (congrArg emb eq),?_⟩
  intro i
  by_cases h : ∃ m, m ∈ t.marks ∧ emb i ∈ m.labels
  · obtain ⟨m,hm,hi⟩ := h
    obtain ⟨ab,bd,da,gg⟩ := square β g win hm
    have found (c : Cell) (hc : Contains (t.board β) (emb i) c) :
        ∃ j, t.board β j = i := by
      obtain ⟨j,_,hj⟩ := hc
      exact ⟨j,emb_inj hj⟩
    simp [Mark.labels] at hi
    rcases hi with u | u | u | u
    · exact found _ (u.symm ▸ ab : Contains (t.board β) (emb i) m.b)
    · exact found _ (u.symm ▸ bd : Contains (t.board β) (emb i) m.d)
    · exact found _ (u.symm ▸ da : Contains (t.board β) (emb i) m.a)
    · exact found _ (u.symm ▸ gg : Contains (t.board β) (emb i) m.g)
  have no (m : Mark) (hm : m ∈ t.marks) : emb i ∉ m.support := by
    intro h'
    apply h
    refine ⟨m,hm,?_⟩
    simp [Mark.labels]
    simp [Mark.support] at h'
    exact h'.imp_right (fun u => u.imp_right Or.inl)
  exact ⟨i,by rw [board,stable no,index_emb]⟩

-- 角格只与树内指定邻格接触时，求解和构造的首步都固定。
theorem first_of_trace {t : Tree} {β : Pos n} {A B : Board n} {qs : List (Pos n)}
    {u : Cell} (r : t.root = emb β) (w : Walk β A β qs B β)
    (vis : ∀ i, i ∈ (β :: qs).map emb → t.Has i)
    (only : ∀ i, t.Has i → Adj t.root i → i = u)
    (len : 0 < qs.length) : ∃ i rest, qs = i :: rest ∧ emb i = u := by
  cases qs with
  | nil => simp at len
  | cons i rest =>
    refine ⟨i,rest,rfl,only _ (vis _ (by simp)) ?_⟩
    rw [r]
    cases w with
    | step _ e _ => exact e

theorem both_first {t : Tree} {β : Pos n} {u : Cell}
    (g : t.Good) (win : t.Within n) (r : t.root = emb β)
    (only : ∀ i, t.Has i → Adj t.root i → i = u)
    (len : 2 < 6*t.marks.length + 2*t.dots.length) :
    (∃ i rest, t.solution β = i :: rest ∧ emb i = u) ∧
    (∃ i rest, t.forward β = i :: rest ∧ emb i = u) := by
  have sol := solve g win r
  have fwd := generate g win r
  exact ⟨first_of_trace r sol.1 (fun i => (visited g win r i).2.mp) only (by
           omega),
         first_of_trace r fwd.1 (fun i => (visited g win r i).1.mp) only (by
           have h := cost g
           simp only [forward,route,List.length_map]
           omega)⟩

#print axioms generate
#print axioms solve
#print axioms square
#print axioms fixed
#print axioms visited
#print axioms bijective
#print axioms both_first

theorem terminals {t : Tree} {β : Pos n} {u : Cell}
    (g : t.Good) (win : t.Within n) (r : t.root = emb β)
    (only : ∀ i, t.Has i → Adj t.root i → i = u)
    (len : 2 < 6*t.marks.length + 2*t.dots.length) :
    ∃ d head tail, t.solution β = d :: head ∧
      (β :: t.solution β).reverse = β :: d :: tail ∧ emb d = u := by
  obtain ⟨⟨d,head,h,e⟩,⟨d',tail,k,f⟩⟩ := both_first g win r only len
  have eq : d = d' := emb_inj (e.trans f.symm)
  subst d'
  exact ⟨d,head,tail,h,by rw [(solve g win r).2.1,List.reverse_reverse,k],e⟩

#print axioms terminals

end Tree
end Upper
