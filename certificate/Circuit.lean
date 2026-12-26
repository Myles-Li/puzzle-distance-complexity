-- SPDX-License-Identifier: MIT
-- 微块拼成单一有向圈。切开一条边可从该边的目的块开始激活全部材料。
import Strips

namespace Upper
open TileCharge Units

namespace Units
-- 只跟踪占格和计数，允许改变门或重排材料。
structure SameSpace (s t : Net) : Prop where
  same : ∀ i, Has s i ↔ Has t i
  pack : Packed s ↔ Packed t
  boxes : total Unit.boxes s = total Unit.boxes t
  dots : total Unit.dots s = total Unit.dots t

namespace SameSpace
variable {s t u v : Net}
theorem refl (s : Net) : SameSpace s s := ⟨fun _ => Iff.rfl,Iff.rfl,rfl,rfl⟩

theorem rev (h : SameSpace s t) : SameSpace t s :=
  ⟨fun i => (h.same i).symm,h.pack.symm,h.boxes.symm,h.dots.symm⟩

theorem trans (h : SameSpace s t) (k : SameSpace t u) : SameSpace s u :=
  ⟨fun i => (h.same i).trans (k.same i),h.pack.trans k.pack,h.boxes.trans k.boxes,h.dots.trans k.dots⟩

theorem cat (h : SameSpace s t) (k : SameSpace u v) : SameSpace (s ++ u) (t ++ v) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rw [has_cat,has_cat,h.same,k.same]
  · rw [pack_cat,pack_cat,h.pack,k.pack]
    simp only [Sep,h.same,k.same]
  · rw [total_cat,total_cat,h.boxes,k.boxes]
  · rw [total_cat,total_cat,h.dots,k.dots]

theorem swap (s t : Net) : SameSpace (s ++ t) (t ++ s) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rw [has_cat,has_cat,or_comm]
  · rw [pack_cat,pack_cat]
    exact ⟨fun h => ⟨h.2.1,h.1,fun i a b => h.2.2 i b a⟩,
           fun h => ⟨h.2.1,h.1,fun i a b => h.2.2 i b a⟩⟩
  · rw [total_cat,total_cat,Nat.add_comm]
  · rw [total_cat,total_cat,Nat.add_comm]

theorem box {m n : Mark} (eq : m.lo = n.lo) : SameSpace [.box m] [.box n] := by
  have h : m.rect = n.rect := by simp [Mark.rect,eq]
  refine ⟨?_,?_,rfl,rfl⟩
  · intro i
    simp [Has,Unit.Has,Unit.tree,Tree.Has,← m.cover,← n.cover,h]
  · simp [Packed,Has]
end SameSpace
end Units

namespace Pipe
-- 一个 2×2 方块只用其左上角命名。Pad p i 表示 i 在这个方块内。
def Pad (p i : Cell) : Prop :=
  p.1 ≤ i.1 ∧ i.1 ≤ p.1+1 ∧ p.2 ≤ i.2 ∧ i.2 ≤ p.2+1

theorem labels (m : Mark) (i : Cell) : i ∈ m.labels ↔ Pad m.lo i :=
  (m.cover i).symm

def Full (P : Cell → Prop) (p : Cell) := ∀ i, Pad p i → P i

structure Hop where
  src : Cell
  m : Mark

def Hop.dst (e : Hop) := e.m.lo
def Hop.valid (e : Hop) := ∃ i, Pad e.src i ∧ Adj i e.m.g

def net (s : List Hop) : Net := s.map fun e => Unit.box e.m

@[simp] theorem net_cons (e : Hop) (s : List Hop) : net (e :: s) = Unit.box e.m :: net s := rfl
theorem net_cat (s t : List Hop) : net (s ++ t) = net s ++ net t := List.map_append _ _ _

theorem Hop.light {P : Cell → Prop} {e : Hop} {s : Net}
    (cl : Closed s P) (mem : Unit.box e.m ∈ s) (entry : Open P e.m.g) :
    Full P e.dst := fun i hi => cl _ mem entry i ((labels _ _).mpr hi)

theorem Hop.carry {P : Cell → Prop} {e : Hop} {s : Net}
    (cl : Closed s P) (mem : Unit.box e.m ∈ s) (h : e.valid) (source : Full P e.src) :
    Full P e.dst := by
  obtain ⟨i,hi,adj⟩ := h
  exact Hop.light cl mem (open_by (source i hi) adj)

-- 这里只记录真正相邻、首尾相接的静态有向边。此处没有实际滑块的步。
inductive Track : Cell → List Hop → Cell → Prop
  | nil {x} : Track x [] x
  | step {e : Hop} {s y} (h : e.valid) (tail : Track e.dst s y) : Track e.src (e :: s) y

theorem Track.append {x y z : Cell} {s t : List Hop} (h : Track x s y) (k : Track y t z) :
    Track x (s ++ t) z := by
  induction h with
  | nil => exact k
  | step e _ ih => exact .step e (ih k)

theorem Track.cut {x y : Cell} {s : List Hop} {e : Hop} (h : Track x s y)
    (he : e ∈ s) : ∃ l r, s = l ++ (e :: r) ∧ Track x l e.src ∧ Track e.dst r y := by
  induction h with
  | nil => simp at he
  | @step d ds y ok tail ih =>
    cases List.mem_cons.mp he with
    | inl eq =>
      subst d
      exact ⟨[],ds,rfl,.nil,tail⟩
    | inr hd =>
      obtain ⟨l,r,eq,pre,post⟩ := ih hd
      exact ⟨d::l,r,congrArg (List.cons d) eq,.step ok pre,post⟩

theorem Track.fire {x y : Cell} {s : List Hop} {P : Cell → Prop} (h : Track x s y)
    (cl : Closed (net s) P) (p : Full P x) : All P (net s) := by
  induction h with
  | nil => exact all_nil P
  | @step e s _ ok _ ih =>
    have first := Hop.carry (e := e) cl (by simp) ok p
    exact all_cons.mpr ⟨fun i hi => first i ((labels _ _).mp hi),ih (closed_cons.mp cl).2 first⟩

def Loop (s : List Hop) := ∃ x, Track x s x

-- 切开指定的边，保留其目的块，用于从任一端启圈和跨面拼圈。
theorem Loop.break_at {s : List Hop} {e : Hop} (h : Loop s) (he : e ∈ s) :
    ∃ tail, Track e.dst tail e.src ∧
      SameSpace (net s) (net (e::tail)) ∧
      (∀ v, v ∈ s ↔ v = e ∨ v ∈ tail) := by
  obtain ⟨_,run⟩ := h
  obtain ⟨l,r,eq,pre,post⟩ := run.cut he
  subst s
  refine ⟨r ++ l,post.append pre,?_,?_⟩
  · rw [net_cat]
    have swap := SameSpace.swap (net l) (net (e::r))
    rw [net_cons e (r ++ l),net_cat]
    exact swap
  · intro v
    rw [mem_cat,List.mem_cons,mem_cat]
    simp only [or_assoc,or_comm,or_left_comm]

theorem Loop.fire {s : List Hop} {e : Hop} {P : Cell → Prop} (h : Loop s) (he : e ∈ s)
    (cl : Closed (net s) P) (p : Open P e.m.g) : All P (net s) := by
  obtain ⟨tail,track,space,cov⟩ := h.break_at he
  have leaf : Closed (net (e::tail)) P := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact cl _ (List.mem_map.mpr ⟨v,(cov _).mpr (List.mem_cons.mp hv),rfl⟩)
  have first := Hop.light (e := e) leaf (by simp) p
  have all : All P (net (e::tail)) :=
    all_cons.mpr ⟨fun i hi => first i ((labels _ _).mp hi),track.fire (closed_cons.mp leaf).2 first⟩
  exact fun i hi => all i ((space.same i).mp hi)

-- 根管把一个门改成空格，故它的入边不再使用。其余每条边仍须相邻。
theorem Loop.change_root {s : List Hop} {e : Hop} (h : Loop s) (he : e ∈ s)
    (m : Mark) (eq : m.lo = e.dst) :
    ∃ q : Net, SameSpace (net s) q ∧ Unit.box m ∈ q ∧ Reach q m.g ∧
      (∀ v ∈ s, v ≠ e → Unit.box v.m ∈ q) := by
  obtain ⟨tail,track,space,cov⟩ := h.break_at he
  have eqv := (SameSpace.box eq.symm).cat (SameSpace.refl (net tail))
  refine ⟨Unit.box m :: net tail,space.trans eqv,by simp,?_,?_⟩
  · intro P cl p
    have first : ∀ i, (Unit.box m).Has i → P i := (closed_cons.mp cl).1 (.inl p)
    have ready : Full P e.dst := by
      rw [← eq]
      exact fun i hi => first i ((labels _ _).mpr hi)
    exact all_cons.mpr ⟨first,track.fire (closed_cons.mp cl).2 ready⟩
  · intro v hv ne
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨v,((cov _).mp hv).resolve_left ne,rfl⟩))

-- 新边必须从原边的起点出发，接到对方原边的目的方块。
def Rewire (a b p : Hop) : Prop := p.src = a.src ∧ p.dst = b.dst ∧ p.valid

theorem Loop.splice {s t : List Hop} {a b p q : Hop} (h : Loop s) (k : Loop t)
    (ha : a ∈ s) (hb : b ∈ t) (fwd : Rewire a b p) (rev : Rewire b a q) :
    ∃ u, Loop u ∧ SameSpace (net s ++ net t) (net u) ∧
      (∀ e ∈ s, e ≠ a → e ∈ u) ∧ (∀ e ∈ t, e ≠ b → e ∈ u) ∧ p ∈ u ∧ q ∈ u := by
  obtain ⟨l,lp,ls,lc⟩ := h.break_at ha
  obtain ⟨r,rp,rs,rc⟩ := k.break_at hb
  obtain ⟨px,py,pv⟩ := fwd
  obtain ⟨qx,qy,qv⟩ := rev
  have first : Track p.src (p::r) q.src := by
    apply Track.step pv
    rwa [py,qx]
  have last : Track q.src (q::l) p.src := by
    apply Track.step qv
    rwa [qy,px]
  refine ⟨(p::r) ++ (q::l),⟨_,first.append last⟩,?_,?_,?_,
    mem_cat.mpr (.inl (by simp)),mem_cat.mpr (.inr (by simp))⟩
  · have lq : SameSpace (net (a::l)) (net (q::l)) :=
      (SameSpace.box (m := a.m) (n := q.m) qy.symm).cat (SameSpace.refl (net l))
    have rp' : SameSpace (net (b::r)) (net (p::r)) :=
      (SameSpace.box (m := b.m) (n := p.m) py.symm).cat (SameSpace.refl (net r))
    rw [net_cat]
    exact (SameSpace.swap _ _).trans ((rs.trans rp').cat (ls.trans lq))
  · intro e he ne
    exact mem_cat.mpr (.inr (List.mem_cons.mpr (.inr (((lc e).mp he).resolve_left ne))))
  · intro e he ne
    exact mem_cat.mpr (.inl (List.mem_cons.mpr (.inr (((rc e).mp he).resolve_left ne))))

-- 每个环的单元都是方块。由空间等价得到不重叠和覆盖，无需假定哈密顿性。
theorem net_counts (s : List Hop) :
    total Unit.boxes (net s) = s.length ∧ total Unit.dots (net s) = 0 := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e s ih =>
    rw [net_cons,total,total,ih.1,ih.2]
    simp [Unit.boxes,Unit.dots,Nat.add_comm]

#print axioms Loop.fire
#print axioms Loop.change_root
#print axioms Loop.splice

-- MARKER
end Pipe
end Upper
