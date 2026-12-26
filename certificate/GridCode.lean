-- SPDX-License-Identifier: MIT
-- 输入只列出各管真正使用的单位边和交口坐标。表可乱序、可有重复。
-- 逐条边直接列举可能的大格原点，无需遍历整个方盘。
import Stockpile
import LatticeCode

namespace Upper.Forge
open TileCharge Lattice Pipe Units
open Grid (Kit Post)
open Physical (coord along across)
open Corner (flip flip_flip)

structure Survey where
  edges : Nat → List Segment
  vertices : List Cell

structure Survey.Ok (s : Survey) (r : Kit) : Prop where
  accurate : ∀ j ∈ r.ids, ∀ e, e ∈ s.edges j ↔ e.Used r j
  hubs : ∀ p, p ∈ s.vertices ↔ Grid.JunctionAt r.drawing p

def Sweep (f : Int → Cell) (a : Int) : Nat → List Cell
  | 0 => []
  | k+1 => f (a + 4*(k:Int)) :: Sweep f a k

theorem sweep_len (f : Int → Cell) (a : Int) (n : Nat) : (Sweep f a n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Sweep,ih]

theorem sweep_mem (f : Int → Cell) (a : Int) (n : Nat) (p : Cell) :
    p ∈ Sweep f a n ↔ ∃ k : Nat, k < n ∧ p = f (a+4*(k:Int)) := by
  induction n with
  | zero => simp [Sweep,Nat.not_lt_zero]
  | succ t ih =>
    rw [Sweep,List.mem_cons,ih]
    constructor
    · rintro (h|⟨k,hx,h⟩)
      · exact ⟨t,by omega,h⟩
      exact ⟨k,by omega,h⟩
    rintro ⟨k,lt,eq⟩
    by_cases equal : k = t
    · subst k
      exact .inl eq
    exact .inr ⟨k,by omega,eq⟩

namespace Survey

def trim (s : Survey) (r : Kit) (p : Cell) : Int :=
  if p ∈ s.vertices then 4*(r.plan.D:Int) else 0

def start (s : Survey) (r : Kit) (j : Nat) (b : Bool) (e : Segment) :=
  baseX r e +
  if selected (r.post j) e && b then 12*r.size.R+8 else
  if e.low = Coarse.source then 12*r.size.R+20 else
  if e.low = Coarse.elbow then 8 else s.trim r e.low

def stop (s : Survey) (r : Kit) (j : Nat) (b : Bool) (e : Segment) :=
  baseX r e +
  if selected (r.post j) e && !b then 12*r.size.R-4 else
    r.size.L - s.trim r e.high

def permit (tag : Option Post) (b : Bool) (e : Segment) :=
  match tag with
  | none => true
  | some u => decide (e = Segment.selected u ∨ u.cut.side e.low = b)

def line (s : Survey) (r : Kit) (j : Nat) (b : Bool) (e : Segment) : List Cell :=
  let a := s.start r j b e
  let z := s.stop r j b e
  if permit (r.post j) b e then Sweep (atLine r e) a (((z-a)/4).toNat+1) else []

def collect (s : Survey) (r : Kit) (j : Nat) (b : Bool) : List Segment → List Cell
  | [] => []
  | e::t => s.line r j b e ++ s.collect r j b t

def sites (s : Survey) (r : Kit) (j : Nat) (b i : Bool) :=
  (s.collect r j b (s.edges j)).map (flip i)

def data (s : Survey) (r : Kit) (j : Nat) (b i : Bool) (ports : Cell → Side → Bool) : Data :=
  let points := s.sites r j b i
  ⟨fun x => decide (x ∈ points),ports,points⟩

variable {r : Kit} {s : Survey} {j n : Nat} {b i : Bool} {p : Cell} {e : Segment}

theorem Ok.trim_eq (ok : s.Ok r) (p : Cell) : s.trim r p = Grid.trim r.drawing r.plan p := by
  unfold trim Grid.trim
  by_cases hit : p ∈ s.vertices
  · rw [if_pos hit,if_pos ((ok.hubs _).mp hit)]
  rw [if_neg hit,if_neg (mt (ok.hubs _).mpr hit)]

theorem Ok.start_eq (ok : s.Ok r) (j : Nat) (b : Bool) (e : Segment) :
    s.start r j b e = front r j b e := by rw [start,front,ok.trim_eq]

theorem Ok.stop_eq (ok : s.Ok r) (j : Nat) (b : Bool) (e : Segment) :
    s.stop r j b e = rear r j b e := by rw [stop,rear,ok.trim_eq]

theorem permit_iff (tag : Option Post) (b : Bool) (e : Segment) :
    permit tag b e = true ↔ remainder tag b e := by
  cases tag <;> simp [permit,remainder]

theorem Ok.line_iff (ok : s.Ok r) (h : Spec r n) :
    p ∈ s.line r j b e ↔ remainder (r.post j) b e ∧ Run r j b e p := by
  unfold line
  rw [ok.start_eq,ok.stop_eq]
  by_cases permit : Survey.permit (r.post j) b e = true
  · rw [if_pos permit,sweep_mem,and_iff_right ((permit_iff _ _ _).mp permit)]
    obtain ⟨_,_,le,left,_⟩ := span h j b e
    have count := Int.toNat_of_nonneg (show 0 ≤ (rear r j b e-front r j b e)/4 from by omega)
    constructor
    · rintro ⟨k,lt,rfl⟩
      rw [run_iff]
      exact ⟨by omega,row_grid h _,by omega,by omega⟩
    intro run
    have eq : atLine r e (along e.axis p) = p := by rw [atLine,← run.2.1,reconstruct]
    have div := ((aligned_dir e.axis p).mp run.1).1
    have bound := run.2.2
    have index := Int.toNat_of_nonneg (show 0 ≤ (along e.axis p-front r j b e)/4 from by omega)
    refine ⟨((along e.axis p-front r j b e)/4).toNat,by omega,?_⟩
    rw [show front r j b e + 4*(((along e.axis p-front r j b e)/4).toNat:Int)
      = along e.axis p from by omega,eq]
  rw [if_neg permit]
  have no := mt (permit_iff (r.post j) b e).mpr permit
  simp [no]

theorem collect_iff {es : List Segment} :
    p ∈ s.collect r j b es ↔ ∃ e ∈ es, p ∈ s.line r j b e := by
  induction es with
  | nil => simp [collect]
  | cons e es ih =>
    rw [collect,mem_cat,ih]
    constructor
    · rintro (hit | ⟨f,mem,hit⟩)
      · exact ⟨e,by simp,hit⟩
      exact ⟨f,List.mem_cons.mpr (.inr mem),hit⟩
    rintro ⟨f,mem,hit⟩
    rcases List.mem_cons.mp mem with rfl|mem
    · exact .inl hit
    exact .inr ⟨f,mem,hit⟩

theorem Ok.sites_iff (ok : s.Ok r) (h : Spec r n) (mem : j ∈ r.ids) :
    p ∈ s.sites r j b i ↔ reflect i (Field r j b) p := by
  rw [sites,List.mem_map]
  constructor
  · rintro ⟨x,inGrid,rfl⟩
    obtain ⟨e,active,hit⟩ := collect_iff.mp inGrid
    obtain ⟨half,run⟩ := (ok.line_iff h).mp hit
    exact reflect_iff.mpr ⟨_,⟨(ok.accurate _ mem _).mp active,half⟩,run⟩
  rintro ⟨e,⟨wire,half⟩,run⟩
  exact ⟨_,collect_iff.mpr ⟨_,(ok.accurate _ mem _).mpr wire,
    (ok.line_iff h).mpr ⟨half,run⟩⟩,flip_flip _ _⟩

theorem Ok.covers (ok : s.Ok r) (h : Spec r n) (mem : j ∈ r.ids)
    {sockets : Cell → Side → Bool} {ports : Cell → Side → Prop}
    (eq : ∀ p d, sockets p d = true ↔ ports p d) :
    (s.data r j b i sockets).Spec (reflect i (Field r j b)) ports :=
  ⟨fun _ => by simp [data,ok.sites_iff h mem],eq,fun _ => (ok.sites_iff h mem).mpr⟩

theorem Ok.line_bound (ok : s.Ok r) (h : Spec r n) (e : Segment) :
    (s.line r j b e).length ≤ n := by
  unfold line
  rw [ok.start_eq,ok.stop_eq]
  split
  · rw [sweep_len]
    obtain ⟨lo,hi,le,_⟩ := span h j b e
    have l := Grid.trim_ge r.drawing r.plan e.low
    have g := Grid.trim_ge r.drawing r.plan e.high
    have room := h.room
    have count := Int.toNat_of_nonneg (show 0 ≤ (rear r j b e-front r j b e)/4 from by omega)
    omega
  exact Nat.zero_le _

theorem Ok.sites_bound (ok : s.Ok r) (h : Spec r n) (j : Nat) (b i : Bool) :
    (s.sites r j b i).length ≤ (s.edges j).length * n := by
  rw [sites,List.length_map]
  generalize s.edges j = es
  induction es with
  | nil => simp [collect]
  | cons e es ih =>
    rw [collect,List.length_append,List.length_cons,Nat.succ_mul]
    have := ok.line_bound (j := j) (b := b) h e
    omega

#print axioms Ok.line_iff
#print axioms Ok.sites_iff
#print axioms Ok.sites_bound

-- MARKER
end Survey
end Upper.Forge
