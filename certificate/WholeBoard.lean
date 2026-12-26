-- SPDX-License-Identifier: MIT
-- 以计费侧给定的同一个标准滑块初盘 B 为终态，消除“另有一盘”的歧义。
import Network

namespace Upper.Network
open TileCharge Units
open Physical (Pos Board Walk emb Square Contains)

variable {n : Nat} {β : Pos n} {B C : Board n} {base s : Net}
  {g : Junction.Net} {u : Junction.Tubes} {vs : List Nat} {D : Nat}
  {chart : Nat → Router} {bank : Nat → Net}

def Exact (B : Board n) (s : Net) :=
  (∀ m, Unit.box m ∈ s → Square B m) ∧
  ∀ i, (∀ m, Unit.box m ∈ s → emb i ∉ m.support) → B i = i

theorem read_same {a : Cell} {i : Pos n} (l : Contains B a (emb i)) (r : Contains C a (emb i)) :
    B i = C i := by
  obtain ⟨j,eq,h⟩ := l
  obtain ⟨k,eq',h'⟩ := r
  have x := Physical.emb_inj eq
  have y := Physical.emb_inj eq'
  subst j k
  exact Physical.emb_inj (h.trans h'.symm)

theorem exact_unique (b : Exact B s) (c : Exact C s) : B = C := by
  funext i
  by_cases h : ∀ m, Unit.box m ∈ s → emb i ∉ m.support
  · rw [b.2 _ h,c.2 _ h]
  have witness : ∃ m, Unit.box m ∈ s ∧ emb i ∈ m.support :=
    Classical.byContradiction (fun no => h (fun m hm g => no ⟨m,hm,g⟩))
  obtain ⟨m,hm,loc⟩ := witness
  obtain ⟨ab,bd,da,_⟩ := b.1 _ hm
  obtain ⟨ab',bd',da',_⟩ := c.1 _ hm
  simp [Mark.support] at loc
  rcases loc with p | p | p
  · rw [← p] at da da'
    exact read_same da da'
  · rw [← p] at ab ab'
    exact read_same ab ab'
  · rw [← p] at bd bd'
    exact read_same bd bd'

theorem Exact.restrict (b : Exact B s) (same : ∀ m, Unit.box m ∈ base ↔ Unit.box m ∈ s) :
    Exact B base :=
  ⟨fun m hm => b.1 _ ((same m).mp hm),fun i hi => b.2 i (fun m hm => hi m ((same _).mpr hm))⟩

theorem Exact.no_new (b : Exact B base) (none : total Unit.boxes s = 0) :
    Exact B (base ++ s) := by
  apply b.restrict
  intro m
  rw [mem_cat]
  exact ⟨fun h => h.elim id (fun g => False.elim (by have x := box_total g; omega)),Or.inl⟩

theorem Exact.contains {ms : List Mark} {tube : Physical.Pipe}
    (matchup : ∀ m, Unit.box m ∈ s ↔ m ∈ ms)
    (squares : ∀ m, m ∈ ms → Square B m)
    (still : ∀ i, tube (emb i) = none → B i = i)
    (occupied : ∀ y, tube y ≠ none → ∃ m ∈ ms, y ∈ m.labels) : Exact B s := by
  refine ⟨fun m hm => squares _ ((matchup _).mp hm),?_⟩
  intro i out
  by_cases e : tube (emb i) = none
  · exact still _ e
  obtain ⟨m,hm,hi⟩ := occupied _ e
  have no := out m ((matchup _).mpr hm)
  have gate : emb i = m.g := by
    simp [Mark.labels] at hi
    simp [Mark.support] at no
    exact ((hi.resolve_left no.1).resolve_left no.2.1).resolve_left no.2.2
  obtain ⟨j,h,k⟩ := (squares _ hm).2.2.2
  have eq := Physical.emb_inj (h.trans gate.symm)
  subst j
  exact Physical.emb_inj (k.trans gate.symm)

theorem assemble_for {r : Unit} (board : Exact B s) (packed : Units.Packed s)
    (member : r ∈ s) (root : r.gate = emb β) (reach : Reach s (emb β))
    (win : ∀ p, Has s p → On n p) :
    ∃ qs, Walk β B β qs id β ∧
      qs.length + 2 = 6*total Unit.boxes s + 2*total Unit.dots s ∧
      ∀ p, p ∈ (β :: qs).map emb ↔ Has s p := by
  obtain ⟨X,qs,path,len,squares,still,vis⟩ :=
    Units.upper packed member (by rwa [root]) root win
  have eq : B = X := exact_unique board ⟨squares,still⟩
  subst X
  exact ⟨qs,path,len,vis⟩

-- 选择 Junction.Tree 后，材料网中只有单格连接会发生改变。
theorem solve {r : Unit} (tree : Junction.Tree g u vs)
    (ok : Setup g chart D bank u vs base n) (seed : Seed bank u base (emb β))
    (board : Exact B base) (member : r ∈ base) (root : r.gate = emb β) :
    ∃ qs, Walk β B β qs id β ∧
      qs.length + 2 = 6*total Unit.boxes base +
        2*(total Unit.dots base + ((16*D-9)*vs.length + Junction.toll g vs)) ∧
      ∀ p, p ∈ (β :: qs).map emb → Has base p ∨ ∃ v ∈ vs, (chart v).zone D p := by
  obtain ⟨s,wire,pack,win,rch,boxes,dots⟩ := build tree ok seed
  obtain ⟨qs,path,len,vis⟩ := assemble_for (board.no_new boxes) pack
    (mem_cat.mpr (.inl member)) root rch win
  rw [total_cat,total_cat,boxes,dots,Nat.add_zero] at len
  refine ⟨qs,path,len,?_⟩
  intro p hp
  exact (has_cat.mp ((vis p).mp hp)).imp_right
    (wire.inside (fun v hv => (ok.ports _ hv).1.1) ok.depth)

-- 首尾都取同一指定邻格。结论与 Physical.Walk.all_proper 直接相接。
theorem terminals {r : Unit} {x : Cell} (tree : Junction.Tree g u vs)
    (ok : Setup g chart D bank u vs base n) (seed : Seed bank u base (emb β))
    (board : Exact B base) (member : r ∈ base) (root : r.gate = emb β)
    (cost : 2 < 6*total Unit.boxes base + 2*total Unit.dots base)
    (only : ∀ i, Has base i → Adj (emb β) i → i = x)
    (away : ∀ v ∈ vs, ∀ i, (chart v).zone D i → ¬ Adj (emb β) i) :
    ∃ qs, Walk β B β qs id β ∧
      qs.length + 2 = 6*total Unit.boxes base +
        2*(total Unit.dots base + ((16*D-9)*vs.length + Junction.toll g vs)) ∧
      ∃ d head tail, qs = d :: head ∧ (β :: qs).reverse = β :: d :: tail ∧ emb d = x := by
  obtain ⟨qs,path,len,vis⟩ := solve tree ok seed board member root
  have contact (p : Pos n) (hp : p ∈ β :: qs) (e : Adj (emb β) (emb p)) : emb p = x := by
    rcases vis _ (List.mem_map.mpr ⟨p,hp,rfl⟩) with here | ⟨v,hv,there⟩
    · exact only _ here e
    · exact False.elim (away v hv _ there e)
  obtain ⟨rs,rev,eq,_⟩ := path.reverse
  have non : 0 < qs.length := by
    generalize (16*D-9)*vs.length = k at len
    omega
  have nrev := congrArg List.length eq
  simp at nrev
  have beginAt {s : List (Pos n)} {A C : Board n} (w : Walk β A β s C β)
      (pos : 0 < s.length) (same : ∀ p, p ∈ β :: s → p ∈ β :: qs) :
      ∃ d head, s = d :: head ∧ emb d = x := by
    cases s with
    | nil => simp at pos
    | cons d rest =>
      cases w with
      | step _ e _ => exact ⟨d,rest,rfl,contact d (same _ (by simp)) e⟩
  obtain ⟨d,head,first,a⟩ := beginAt path non (fun _ h => h)
  obtain ⟨f,tail,last,b⟩ := beginAt rev (by omega) (fun p h => by
    rw [eq,Physical.rev_member] at h
    exact h)
  have same : d = f := Physical.emb_inj (a.trans b.symm)
  subst f
  exact ⟨qs,path,len,d,head,tail,first,by rw [← eq,last],a⟩

#print axioms exact_unique
#print axioms solve
#print axioms terminals

end Upper.Network
