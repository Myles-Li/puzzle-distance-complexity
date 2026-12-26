-- SPDX-License-Identifier: MIT
-- 不用预先交付树。几何材料中从选定单元的门能激活其余单元就足够。
import FiniteUpper

namespace Upper
open TileCharge Physical

inductive Unit where
  | dot (c : Cell)
  | box (m : Mark)

namespace Unit

def tree : Unit → Tree
  | .dot c => .dot c
  | .box m => .box m

def gate (u : Unit) := u.tree.root
def Has (u : Unit) := u.tree.Has
def boxes : Unit → Nat
  | .dot _ => 0
  | .box _ => 1

def dots : Unit → Nat
  | .dot _ => 1
  | .box _ => 0

theorem gate_in (u : Unit) : u.Has u.gate := u.tree.root_in
theorem good (u : Unit) : u.tree.Good := by cases u <;> trivial
end Unit

def Tree.units : Tree → List Unit
  | .dot c => [.dot c]
  | .box m => [.box m]
  | .join a b _ => a.units ++ b.units

theorem Tree.unit_mem (t : Tree) (i : Cell) :
    t.Has i ↔ ∃ u ∈ t.units, u.Has i := by
  induction t with
  | dot c => simp [units,Unit.Has,Unit.tree]
  | box m => simp [units,Unit.Has,Unit.tree]
  | join a b x ia ib =>
    rw [Has,ia,ib,units]
    constructor
    · rintro (⟨u,h,g⟩ | ⟨u,h,g⟩)
      · exact ⟨u,mem_cat.mpr (.inl h),g⟩
      · exact ⟨u,mem_cat.mpr (.inr h),g⟩
    · rintro ⟨u,h,g⟩
      exact (mem_cat.mp h).imp (fun k => ⟨u,k,g⟩) (fun k => ⟨u,k,g⟩)

theorem Tree.box_mem (t : Tree) (m : Mark) : Unit.box m ∈ t.units ↔ m ∈ t.marks := by
  induction t with
  | dot c => simp [units,marks]
  | box m => simp [units,marks]
  | join a b x ia ib => rw [units,marks,mem_cat,mem_cat,ia,ib]

theorem Tree.dot_mem (t : Tree) (c : Cell) : Unit.dot c ∈ t.units ↔ c ∈ t.dots := by
  induction t with
  | dot c => simp [units,dots]
  | box m => simp [units,dots]
  | join a b x ia ib => rw [units,dots,mem_cat,mem_cat,ia,ib]

namespace Units

abbrev Net := List Unit

def Has (s : Net) (i : Cell) := ∃ u ∈ s, u.Has i
def Sep (s t : Net) := ∀ i, Has s i → Has t i → False

def Packed : Net → Prop
  | [] => True
  | u :: rest => (∀ i, u.Has i → ¬ Has rest i) ∧ Packed rest

def total (w : Unit → Nat) : Net → Nat
  | [] => 0
  | u :: s => w u + total w s

theorem total_cat (w : Unit → Nat) (s t : Net) :
    total w (s ++ t) = total w s + total w t := by
  induction s with
  | nil => simp [total]
  | cons u s ih => simp [total,ih,Nat.add_assoc]

theorem tree_counts (t : Tree) :
    total Unit.boxes t.units = t.marks.length ∧ total Unit.dots t.units = t.dots.length := by
  induction t with
  | dot => exact ⟨rfl,rfl⟩
  | box => exact ⟨rfl,rfl⟩
  | join a b _ ia ib =>
    simp [Tree.units,Tree.marks,Tree.dots,total_cat,ia.1,ia.2,ib.1,ib.2]

theorem has_cons {s : Net} {u : Unit} {i : Cell} : Has (u :: s) i ↔ u.Has i ∨ Has s i := by
  constructor
  · rintro ⟨v,h,g⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl g
    · exact .inr ⟨v,h,g⟩
  · rintro (g | ⟨v,h,g⟩)
    · exact ⟨u,by simp,g⟩
    · exact ⟨v,List.mem_cons.mpr (.inr h),g⟩

theorem has_cat {s t : Net} {i : Cell} : Has (s ++ t) i ↔ Has s i ∨ Has t i := by
  constructor
  · rintro ⟨v,h,g⟩
    exact (mem_cat.mp h).imp (fun k => ⟨v,k,g⟩) (fun k => ⟨v,k,g⟩)
  · rintro (⟨v,h,g⟩ | ⟨v,h,g⟩)
    · exact ⟨v,mem_cat.mpr (.inl h),g⟩
    · exact ⟨v,mem_cat.mpr (.inr h),g⟩

theorem pack_cat {s t : Net} : Packed (s ++ t) ↔ Packed s ∧ Packed t ∧ Sep s t := by
  induction s with
  | nil => simp [Packed,Sep,Has]
  | cons u s ih =>
    rw [show (u::s) ++ t = u::(s ++ t) from rfl, Packed, ih, Packed]
    constructor
    · rintro ⟨no,hp,hq,h⟩
      refine ⟨⟨fun i hi g => no i hi (has_cat.mpr (.inl g)),hp⟩,hq,?_⟩
      intro i hi g
      exact (has_cons.mp hi).elim (fun k => no i k (has_cat.mpr (.inr g))) (fun k => h i k g)
    · rintro ⟨⟨no,hp⟩,hq,h⟩
      refine ⟨?_,hp,hq,(fun i hi g => h i (has_cons.mpr (.inr hi)) g)⟩
      intro i hi g
      exact (has_cat.mp g).elim (no i hi) (h i (has_cons.mpr (.inl hi)))

def Open (P : Cell → Prop) (i : Cell) : Prop := P i ∨ ∃ x, P x ∧ Adj x i

-- 几何闭包，P 只表示已经接触到的格子，没有排列或轨迹信息。
def Closed (s : Net) (P : Cell → Prop) :=
  ∀ u ∈ s, Open P u.gate → ∀ i, u.Has i → P i

def Reach (s : Net) (r : Cell) :=
  ∀ P : Cell → Prop, Closed s P → P r → ∀ i, Has s i → P i

theorem closed_cat {s t : Net} {P : Cell → Prop} :
    Closed (s ++ t) P ↔ Closed s P ∧ Closed t P := by
  constructor
  · intro h
    exact ⟨fun u hu => h u (mem_cat.mpr (.inl hu)),fun u hu => h u (mem_cat.mpr (.inr hu))⟩
  · intro h u hu
    exact (mem_cat.mp hu).elim (h.1 u) (h.2 u)

-- 从剩余单元中抽任意一枚，不改变其他项的集合、权重与不相交条件。
theorem select {u : Unit} {s : Net} (hs : Packed s) (hu : u ∈ s) :
    ∃ t : Net, Packed t ∧ (∀ i, u.Has i → ¬ Has t i) ∧
      (∀ v, v ∈ s ↔ v = u ∨ v ∈ t) ∧
      (∀ w, total w s = w u + total w t) ∧ s.length = t.length + 1 := by
  induction s with
  | nil => simp at hu
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := hs
    cases List.mem_cons.mp hu with
    | inl eq =>
      subst a
      exact ⟨s,hs,ha,fun _ => List.mem_cons,fun _ => rfl,rfl⟩
    | inr mem =>
      obtain ⟨t,ht,dis,cov,wt,le⟩ := ih hs mem
      have sub (i : Cell) (h : Has t i) : Has s i := by
        obtain ⟨v,hv,g⟩ := h
        exact ⟨v,(cov v).mpr (.inr hv),g⟩
      refine ⟨a::t,⟨fun i hi g => ha i hi (sub i g),ht⟩,?_,?_,?_,by simp [le]⟩
      · intro i hi g
        exact (has_cons.mp g).elim (fun p => ha i p ⟨u,mem,hi⟩) (dis i hi)
      · intro v
        simp only [List.mem_cons,cov,or_left_comm]
      · intro w
        simp only [total,wt w]
        omega

def Split (s : Net) (t : Tree) (rest : Net) : Prop :=
  t.Good ∧ Packed rest ∧ (∀ i, t.Has i → ¬ Has rest i) ∧
  (∀ u, u ∈ s ↔ u ∈ t.units ∨ u ∈ rest) ∧
  (∀ w, total w s = total w t.units + total w rest)

theorem start {s : Net} (h : Packed s) {u : Unit} (hu : u ∈ s) :
    ∃ rest, Split s u.tree rest := by
  obtain ⟨r,hr,dis,cov,cnt,_⟩ := select h hu
  have eq : u.tree.units = [u] := by cases u <;> rfl
  refine ⟨r,u.good,hr,dis,?_,?_⟩
  · intro v
    simp [cov v,eq]
  · intro w
    simp [cnt w,eq,total]

theorem advance {s r : Net} {t : Tree} (cut : Split s t r) (reach : Reach s t.root)
    (ne : r ≠ []) : ∃ u ∈ r, ∃ x, t.Has x ∧ Adj x u.gate := by
  obtain ⟨_,_,dis,cov,_⟩ := cut
  apply Classical.byContradiction
  intro bad
  have closed : Closed s t.Has := by
    intro u hu front i hi
    cases (cov u).mp hu with
    | inl h => exact (t.unit_mem i).mpr ⟨u,h,hi⟩
    | inr h =>
      rcases front with gate | ⟨x,hx,e⟩
      · exact False.elim (dis _ gate ⟨u,h,u.gate_in⟩)
      · exact False.elim (bad ⟨u,h,x,hx,e⟩)
  cases r with
  | nil => exact ne rfl
  | cons a r =>
    have mem : a ∈ a :: r := by simp
    have here := reach _ closed t.root_in _ ⟨a,(cov a).mpr (.inr mem),a.gate_in⟩
    exact dis _ here ⟨a,mem,a.gate_in⟩

theorem extend {s r : Net} {t : Tree} (cut : Split s t r)
    {u : Unit} (hu : u ∈ r) {x : Cell} (hx : t.Has x) (adj : Adj x u.gate) :
    ∃ r', Split s (.join t u.tree x) r' ∧ r.length = r'.length + 1 := by
  obtain ⟨good,pack,dis,cov,cnt⟩ := cut
  obtain ⟨r',pg,next,full,wt,le⟩ := select pack hu
  have eq : u.tree.units = [u] := by cases u <;> rfl
  have sep : t.Sep u.tree := fun i hi g => dis i hi ⟨u,hu,g⟩
  refine ⟨r',⟨⟨good,u.good,hx,adj,sep⟩,pg,?_,?_,?_⟩,le⟩
  · intro i hi h
    cases hi with
    | inl p =>
      obtain ⟨v,hv,g⟩ := h
      exact dis i p ⟨v,(full v).mpr (.inr hv),g⟩
    | inr p => exact next i p h
  · intro v
    rw [cov v, full v, Tree.units, mem_cat, eq]
    simp [or_assoc]
  · intro w
    rw [cnt w,wt w,Tree.units,total_cat,eq,total,total]
    omega

def Assembled (s : Net) (r : Cell) (t : Tree) : Prop :=
  t.Good ∧ t.root = r ∧ (∀ u, u ∈ s ↔ u ∈ t.units) ∧
    t.marks.length = total Unit.boxes s ∧ t.dots.length = total Unit.dots s

theorem finish (k : Nat) {s r : Net} {t : Tree} (le : r.length ≤ k)
    (cut : Split s t r) (reach : Reach s t.root) :
    ∃ a, Assembled s t.root a := by
  induction k generalizing r t with
  | zero =>
    cases r with
    | cons => simp at le
    | nil =>
      obtain ⟨g,_,_,cov,cnt⟩ := cut
      exact ⟨t,g,rfl,fun u => by simpa using cov u,
        by rw [cnt,total,(tree_counts t).1,Nat.add_zero],
        by rw [cnt,total,(tree_counts t).2,Nat.add_zero]⟩
  | succ k ih =>
    by_cases empty : r = []
    · exact ih (by simp [empty]) cut reach
    obtain ⟨u,hu,x,hx,adj⟩ := advance cut reach empty
    obtain ⟨r',next,len⟩ := extend cut hu hx adj
    exact ih (r := r') (t := .join t u.tree x) (by omega) next reach

theorem assemble {s : Net} {u : Unit} (h : Packed s) (hu : u ∈ s)
    (reach : Reach s u.gate) : ∃ a, Assembled s u.gate a := by
  obtain ⟨r,cut⟩ := start h hu
  exact finish r.length (Nat.le_refl _) cut reach

theorem Assembled.has {s : Net} {r : Cell} {t : Tree} (a : Assembled s r t) (i : Cell) :
    t.Has i ↔ Has s i := by
  rw [t.unit_mem]
  simp only [Has,a.2.2.1]

theorem Assembled.box {s : Net} {r : Cell} {t : Tree} (a : Assembled s r t) (m : Mark) :
    m ∈ t.marks ↔ Unit.box m ∈ s := by
  rw [← t.box_mem,a.2.2.1]

-- 从激活闭包直接得到真走法、解长、所有块的终态以及未受影响的数字。
theorem upper {s : Net} {u : Unit} (h : Packed s) (hu : u ∈ s)
    (reach : Reach s u.gate) {n : Nat} {β : Pos n} (r : u.gate = emb β)
    (win : ∀ i, Has s i → On n i) :
    ∃ B : Board n, ∃ qs, Walk β B β qs id β ∧
      qs.length + 2 = 6 * total Unit.boxes s + 2 * total Unit.dots s ∧
      (∀ m, Unit.box m ∈ s → Square B m) ∧
      (∀ i, (∀ m, Unit.box m ∈ s → emb i ∉ m.support) → B i = i) ∧
      (∀ c, c ∈ (β :: qs).map emb ↔ Has s c) := by
  obtain ⟨a,ok⟩ := assemble h hu reach
  have g := ok.1
  have w : a.Within n := fun i hi => win _ ((ok.has i).mp hi)
  have root := ok.2.1.trans r
  obtain ⟨sol,_,len⟩ := Tree.solve g w root
  rw [ok.2.2.2.1,ok.2.2.2.2] at len
  refine ⟨a.board β,a.solution β,sol,len,?_,?_,?_⟩
  · exact fun m hm => Tree.square β g w ((ok.box m).mpr hm)
  · intro i hi
    have out (m : Mark) (hm : m ∈ a.marks) : emb i ∉ m.support := hi m ((ok.box m).mp hm)
    rw [Tree.board,Tree.stable out,index_emb]
  · intro c
    rw [(Tree.visited g w root c).2,ok.has]

#print axioms assemble
#print axioms upper

-- MARKER

end Units
end Upper
