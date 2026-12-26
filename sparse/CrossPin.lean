-- 外边箱压平两轴上的全部余类坐标。改变的不仅是终点，也包括实线的横截坐标。
import sparse.CrossDelay
import sparse.MeshTrip
namespace Rated.Mixed
open SlideCore SharedGrid SharedLine.Spot TimedDrain
open SharedLine (total total_mono total_change total_const)
variable {k b n N D R s h J H P i j l t r x y a c d : Nat} {p f : Plane k b}
  {z : SlotPlan k b N} {u v : Bool} {X Y : Dest} {m : Map}


def rim (k i : Nat) := i=0 ∨ i+1=k
instance (k i : Nat) : Decidable (rim k i) := inferInstanceAs (Decidable (i=0 ∨ i+1=k))
def squash (k i a : Nat) := if rim k i then 0 else a
def stamp (k : Nat) (w a : Cell) := (squash k w.1 a.1,squash k w.2 a.2)
def base (k b s : Nat) (w a : Cell) := cornerAt b s w (stamp k w a)

theorem squash_le (k i a : Nat) : squash k i a≤a := by unfold squash;split <;>omega
theorem squash_lt (k i : Nat) (h : a<R) : squash k i a<R := Nat.lt_of_le_of_lt (squash_le _ _ _) h
theorem stamp_lt (k : Nat) (w : Cell) {a : Cell} (e : inside R a) : inside R (stamp k w a) :=
  ⟨squash_lt _ _ e.1,squash_lt _ _ e.2⟩

structure Pin (R : Nat) where
  atPoint : Cell
  good : inside R atPoint

def edgeAxis (q : Mesh k b R s) (ar : a<R) : Axis k b where
  wire := fun i t => peg s (squash k i a) t
  size := by have := q.depth;omega
  apart := by
    intro r
    constructor
    · intro i _
      have := Nat.zero_le (squash k r a*s)
      dsimp only [peg,block]
      omega
    intro i j i4 j4 eq
    have h := peg_gap q.pitch j4 i4 eq (by omega)
    omega
  distinct := by
    intro r i j i4 j4 eq
    exact (peg_gap (v:=squash k r a) (t:=0) q.pitch i4 j4 eq (by omega)).1
  away := fun _ _ t4 => q.room (squash_lt _ _ ar) t4

def Pin.plot (f : Pin R) (q : Mesh k b R s) : Plane k b :=
  ⟨edgeAxis q f.good.1,edgeAxis q f.good.2⟩

theorem Pin.covered (f : Pin R) (q : Mesh k b R s) : Covered R s (f.plot q) :=
  ⟨fun r _ _ => ⟨_,squash_lt k r f.good.1,rfl⟩,
    fun r _ _ => ⟨_,squash_lt k r f.good.2,rfl⟩⟩

-- 对角色零规范化。角色一和同一对原坐标换轴后使用相同的逻辑公式。
def rot (r : Nat) (x : Cell) : Cell := if r=0 then x else (x.2,x.1)
def orient (r : Nat) (x y : Nat) := rot r (x,y)

theorem rot_inside {w : Cell} (e : inside k w) (r : Nat) : inside k (rot r w) := by
  unfold rot;split
  · exact e
  exact ⟨e.2,e.1⟩
theorem rot_dist (r : Nat) (x y : Cell) : dist (rot r x) (rot r y)=dist x y := by
  unfold rot;split <;> simp only [dist] <;>omega

structure Arc where
  src : Cell
  dst : Cell
  role : Nat
  incoming : Nat
  outgoing : Nat

def Arc.valid (z : Arc) (k R : Nat) :=
  inside k z.src ∧ inside k z.dst ∧ z.role<2 ∧ z.incoming<R ∧ z.outgoing<R

def Arc.left (z : Arc) (f : Pin R) := if z.role=0 then (f.atPoint.1,z.incoming)
  else (z.incoming,f.atPoint.2)
def Arc.right (z : Arc) (f : Pin R) := if z.role=0 then (z.outgoing,f.atPoint.2)
  else (f.atPoint.1,z.outgoing)
def Arc.elbow (z : Arc) := if z.role=0 then (z.src.1,z.dst.2) else (z.dst.1,z.src.2)
def Arc.U (z : Arc) (f : Pin R) (k b s : Nat) := base k b s z.src (z.left f)
def Arc.T (z : Arc) (f : Pin R) (k b s : Nat) := base k b s z.dst (z.right f)
def Arc.E (z : Arc) (f : Pin R) (k b s : Nat) := base k b s z.elbow f.atPoint

variable {w : Arc}
theorem Arc.bounds (e : w.valid k R) (f : Pin R) :
    inside R (w.left f) ∧ inside R (w.right f) ∧ inside k w.elbow := by
  obtain ⟨x,y,_,a,c⟩ := e
  simp only [left,right,elbow]
  split
  · exact ⟨⟨f.good.1,a⟩,⟨c,f.good.2⟩,⟨x.1,y.2⟩⟩
  exact ⟨⟨a,f.good.2⟩,⟨f.good.1,c⟩,⟨y.1,x.2⟩⟩

#print axioms Pin.covered
end Rated.Mixed

