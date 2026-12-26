-- SPDX-License-Identifier: MIT
-- 沿每一条正向粗格边取 4×4 大格的左上角集合。交口截尾，根部与对角开关另留装配区。
import RouteMap

namespace Upper.Forge
open TileCharge Coarse Lattice
open Grid (Kit Post Scale Lane JunctionAt trim)
open Physical (coord along across)

def selected (o : Option Post) (e : Segment) : Bool :=
  match o with
  | none => false
  | some u => decide (e = Segment.selected u)

def remainder (u : Option Post) (b : Bool) (e : Segment) : Prop :=
  match u with
  | none => True
  | some t => e = Segment.selected t ∨ t.cut.side e.low = b

def Enables (r : Kit) (j : Nat) (b : Bool) (e : Segment) :=
  e.Used r j ∧ remainder (r.post j) b e

def baseX (r : Kit) (e : Segment) := r.size.row (along e.axis e.low)
def baseY (r : Kit) (e : Segment) := r.size.row (across e.axis e.low)

noncomputable def front (r : Kit) (j : Nat) (b : Bool) (e : Segment) :=
  baseX r e +
  if selected (r.post j) e && b then 12*r.size.R+8 else
  if e.low = source then 12*r.size.R+20 else
  if e.low = elbow then 8 else trim r.drawing r.plan e.low

noncomputable def rear (r : Kit) (j : Nat) (b : Bool) (e : Segment) :=
  baseX r e +
  if selected (r.post j) e && !b then 12*r.size.R-4 else
    r.size.L - trim r.drawing r.plan e.high

def Run (r : Kit) (j : Nat) (b : Bool) (e : Segment) (x : Cell) :=
  Aligned x ∧ across e.axis x = baseY r e ∧
  front r j b e ≤ along e.axis x ∧ along e.axis x ≤ rear r j b e

def Field (r : Kit) (j : Nat) (b : Bool) (x : Cell) :=
  ∃ e, Enables r j b e ∧ Run r j b e x

variable {r : Kit} {n j : Nat} {b i : Bool} {e : Segment} {x z : Cell}

theorem row_grid (h : Spec r n) (k : Int) : r.size.row k % 4 = 0 := by
  rw [Scale.row,Int.mul_emod,h.aligned]
  simp

theorem trim_props (h : Spec r n) (p : Cell) :
    0 ≤ trim r.drawing r.plan p ∧ trim r.drawing r.plan p + 100 ≤ r.size.R ∧
    trim r.drawing r.plan p % 4 = 0 := by
  have sz := h.small.1
  unfold trim
  split <;> omega

theorem trim_zero (out : ¬ JunctionAt r.drawing x) : trim r.drawing r.plan x = 0 := by
  unfold trim
  rw [if_neg out]

theorem source_clear (h : Spec r n) : ¬ JunctionAt r.drawing source := by
  rintro ⟨v,hv,p⟩
  exact (h.drawing.off _ hv).1 p

theorem elbow_clear (h : Spec r n) : ¬ JunctionAt r.drawing elbow := by
  rintro ⟨v,hv,p⟩
  exact (h.drawing.off _ hv).2 p

theorem aligned_dir (i : Bool) (x : Cell) :
    Aligned x ↔ along i x % 4 = 0 ∧ across i x % 4 = 0 := by
  cases i <;> simp [Aligned,along,across,and_comm]

theorem big_dir (i : Bool) (p x : Cell) :
    Pipe.Big p x ↔ along i p ≤ along i x ∧ along i x ≤ along i p+3 ∧
      across i p ≤ across i x ∧ across i x ≤ across i p+3 := by
  cases i <;> simp [Pipe.Big,along,across] <;> omega

theorem axis_values (i : Bool) (x y : Int) :
    along i (coord i x y) = x ∧ across i (coord i x y) = y := by
  cases i <;> exact ⟨rfl,rfl⟩

theorem reconstruct (i : Bool) (p : Cell) : coord i (along i p) (across i p) = p := by
  cases i <;> rfl

theorem same_xy {p q : Cell} (i : Bool) (x : along i p = along i q)
    (y : across i p = across i q) : p = q := by
  rw [← reconstruct i p,x,y,reconstruct]

theorem span (h : Spec r n) (j : Nat) (b : Bool) (e : Segment) :
    baseX r e + trim r.drawing r.plan e.low ≤ front r j b e ∧
    rear r j b e ≤ baseX r e + r.size.L - trim r.drawing r.plan e.high ∧
    front r j b e ≤ rear r j b e ∧
    front r j b e % 4 = 0 ∧ rear r j b e % 4 = 0 := by
  have left := trim_props h e.low
  have right := trim_props h e.high
  have lo : baseX r e % 4 = 0 := row_grid h _
  have hi := h.aligned
  have wide := r.size.wide
  have thick := r.size.thick
  have atElbow : e.low = elbow → trim r.drawing r.plan e.low = 0 :=
    fun eq => trim_zero (by rw [eq]; exact elbow_clear h)
  have low : e.low ≠ source ∨ selected (r.post j) e = false := by
    cases z : r.post j with
    | none => exact .inr rfl
    | some u =>
      by_cases eq : e = Segment.selected u
      · subst e
        exact .inl (h.normal (e := Segment.selected u) (h.marks _ _ z).2.1.wire (h.marks _ _ z).1).1
      · exact .inr (by simp [selected,eq])
  by_cases start : e.low = source
  · have cut := low.resolve_left (fun n => n start)
    simp only [front,rear,cut,Bool.false_and,Bool.false_eq_true,if_false,if_pos start]
    omega
  by_cases el : e.low = elbow
  · have := atElbow el
    have sep : elbow ≠ source := by decide
    cases b <;> cases cut : selected (r.post j) e <;>
      simp [front,rear,cut,start,el,sep] <;> simp [el] at left this <;> omega
  cases b <;> cases cut : selected (r.post j) e <;> simp [front,rear,cut,start,el] <;> omega

def atLine (r : Kit) (e : Segment) (x : Int) := coord e.axis x (baseY r e)

theorem run_iff (r : Kit) (j : Nat) (b : Bool) (e : Segment) (x : Int) :
    Run r j b e (atLine r e x) ↔
      x % 4 = 0 ∧ baseY r e % 4 = 0 ∧ front r j b e ≤ x ∧ x ≤ rear r j b e := by
  rw [Run,aligned_dir e.axis,atLine,(axis_values _ _ _).1,(axis_values _ _ _).2]
  simp [and_assoc]

theorem endpoints (h : Spec r n) (j : Nat) (b : Bool) (e : Segment) :
    Run r j b e (atLine r e (front r j b e)) ∧ Run r j b e (atLine r e (rear r j b e)) := by
  obtain ⟨_,_,lr,lf,rt⟩ := span h j b e
  rw [run_iff,run_iff]
  exact ⟨⟨lf,row_grid h _,Int.le_refl _,lr⟩,rt,row_grid h _,lr,Int.le_refl _⟩

theorem Run.lane (h : Spec r n) (path : Run r j b e x) (mem : Pipe.Big x z) :
    Lane r.drawing r.plan r.size e.axis e.low z := by
  have point := (big_dir e.axis _ _).mp mem
  obtain ⟨_,height,hx,hx'⟩ := path
  obtain ⟨l,r',_⟩ := span h j b e
  change baseX r e + trim r.drawing r.plan e.low ≤ along e.axis z ∧
    along e.axis z ≤ baseX r e + r.size.L + 3 - trim r.drawing r.plan e.high ∧
    baseY r e ≤ across e.axis z ∧ across e.axis z ≤ baseY r e + 3 ∧ _
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro eq
  have tip := h.small.2.2 e.axis
  have zero : baseX r e = 0 := by
    cases k : e.axis <;> simp [baseX,k,eq,along,source,Scale.row_zero]
  rw [front,zero,if_pos eq] at hx
  split at hx <;> omega

theorem nonneg_row (t : Scale) {i : Int} (h : 0 ≤ i) : 0 ≤ t.row i :=
  Int.mul_nonneg (Int.le_of_lt t.positive) h

theorem Lane_fit (h : Spec r n) (used : e.Used r j)
    (mem : Lane r.drawing r.plan r.size e.axis e.low x) : On n x := by
  obtain ⟨lo,hi,up,side⟩ := h.inside _ _ used
  have a := nonneg_row r.size lo
  have c := nonneg_row r.size hi
  have f := Grid.trim_ge r.drawing r.plan e.low
  have t := Grid.trim_ge r.drawing r.plan e.high
  rw [on_iff]
  rcases e with ⟨p,i⟩
  cases i <;> simp [Segment.high,Grid.Lane,Grid.ahead,southOf,eastOf,Scale.row_next,along,across]
    at a c up side f t mem <;> omega

theorem Field.fit (h : Spec r n) (p : Foot (Field r j b) x) : On n x := by
  obtain ⟨_,⟨_,⟨u,_⟩,path⟩,mem⟩ := p
  exact Lane_fit h u (path.lane h mem)

theorem Field.aligned (p : Field r j b x) : Aligned x := by
  obtain ⟨_,_,path⟩ := p
  exact path.1

theorem Field.print (h : Spec r n) (p : Foot (Field r j b) x) :
    Grid.Printed r.drawing r.plan r.size x j := by
  obtain ⟨_,⟨e,⟨u,_⟩,path⟩,mem⟩ := p
  exact ⟨_,_,u,.line (path.lane h mem)⟩

-- 只用有限方盘得到上界枚举，不依赖预先交付的实格串。
def cellsRow (x : Int) : Nat → List Cell
  | 0 => []
  | k+1 => (x,k) :: cellsRow x k

def cellsGrid (n : Nat) : Nat → List Cell
  | 0 => []
  | k+1 => cellsRow k n ++ cellsGrid n k

def cells (n : Nat) := cellsGrid n n

theorem cells_cover {p : Cell} (h : On n p) : p ∈ cells n := by
  obtain ⟨i,rfl⟩ := h
  have row : ∀ k, i.2.val < k → Physical.emb i ∈ cellsRow i.1.val k := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro lt
      rw [cellsRow,List.mem_cons]
      by_cases eq : i.2.val = k
      · subst k
        exact .inl rfl
      · exact .inr (ih (by omega))
  suffices grid : ∀ k, i.1.val < k → Physical.emb i ∈ cellsGrid n k from grid n i.1.isLt
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro lt
    rw [cellsGrid,mem_cat]
    by_cases eq : i.1.val = k
    · subst k
      exact .inl (row _ i.2.isLt)
    · exact .inr (ih (by omega))

theorem Field.bounded (h : Spec r n) (j : Nat) (b : Bool) : Bounded (Field r j b) :=
  ⟨cells n,fun i hi => cells_cover (Field.fit h ⟨i,hi,by unfold Pipe.Big; omega⟩)⟩

-- MARKER
end Upper.Forge
