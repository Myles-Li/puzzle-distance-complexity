-- 有向箱段坐标。若反向编号，同时反转大箱顺序和箱内顺序。
import sparse.MeshRun
namespace Rated
open SlideCore SharedGrid RatedLine TimedDrain
variable {k b R s d i j t r x y l a c n N P Q J h H sup cap : Nat}

def border (k d l i : Nat) := l*(k*d)+1+i*d
def beacon (k d l x i : Nat) := block (k*d) l (block d i (oriented d l x))+1

theorem rev_block (ik : i<k) (xd : x<d) (l : Nat) :
    oriented (k*d) l (block d i x) = block d (oriented k l i) (oriented d l x) := by
  have eq : (k-1-i)*d+i*d+d=k*d := by
    rw [←Nat.add_mul,←Nat.succ_mul,show (k-1-i+i).succ=k by omega]
  have := Nat.zero_le ((k-1-i)*d)
  have := Nat.zero_le (i*d)
  unfold oriented block
  split
  · rfl
  omega

theorem beacon_code (ik : i<k) (xd : x<d) (l : Nat) :
    code (k*d) l (block d i x)=beacon k d l x (oriented k l i) := by
  rw [code,rev_block ik xd];rfl

theorem beacon_ok (xd : x<d) (k l i : Nat) :
    border k d l i≤beacon k d l x i ∧ beacon k d l x i<border k d l (i+1) := by
  have := orient_bound l xd
  unfold border beacon block
  rw [Nat.succ_mul]
  omega

theorem border_le (k d l : Nat) (le : i≤j) : border k d l i≤border k d l j :=
  Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ le)

theorem border_end (k d l : Nat) : border k d l k=(l+1)*(k*d)+1 := by
  rw [border,Nat.succ_mul];omega

theorem wall_separate (k d : Nat) (lt : l<r) : border k d l k ≤ border k d r 0 := by
  have e := Nat.mul_le_mul_right (k*d) (show l+1≤r from lt)
  rw [border_end,border,Nat.zero_mul];omega

structure Pattern (R : Nat) where
  input : Nat → Nat
  output : Nat → Nat
  inc : ∀ i, input i<R
  out : ∀ i, output i<R

variable {g : Pattern R}

def Pattern.fits (g : Pattern R) (e : Leg) :=
  e.input=g.input e.role ∧ e.output=g.output e.role

def hPattern (f : Season R) : Pattern R :=
  ⟨fun i => (f.dst i).2,fun i => (f.src i).2,fun _ => (f.dstOk _).2,fun _ => (f.srcOk _).2⟩
def vPattern (f : Season R) : Pattern R :=
  ⟨fun i => (f.src i).1,fun i => (f.dst i).1,fun _ => (f.srcOk _).1,fun _ => (f.dstOk _).1⟩

def sign (l : Nat) := l%4/2
def Pattern.first (g : Pattern R) (k d s l : Nat) := beacon k d l (g.input (sign l)*s) 0
def Pattern.dest (g : Pattern R) (k d s l : Nat) := beacon k d l (g.output (sign l)*s)

def strip (w : FitsWidth k d R s) (db : d≤b) (g : Pattern R)
    (lk : l<4*k) : Strip k (4*k*(k*d)) b where
  left := l*(k*d)
  wall := border k d l
  dest := g.dest k d s l
  first := g.first k d s l
  head := by rw [border,Nat.zero_mul,Nat.add_zero]
  endS := by
    rw [border_end]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ lk) _
  firstOK := beacon_ok (w.place (g.inc _)) _ _ _
  lastOK := fun _ _ => beacon_ok (w.place (g.out _)) _ _ _
  width := fun i _ => Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left i db)

def Pattern.grid (g : Pattern R) (w : FitsWidth k d R s) (db : d≤b) :
    System (4*k) k (4*k*(k*d)) b where
  line := fun l => if z : l<4*k then strip w db g z else
    strip w db g (show 0<4*k by have := w.1;omega)
  apart := by
    intro i j ik jk lt
    simp only [dif_pos ik,dif_pos jk]
    exact wall_separate _ _ lt

theorem Pattern.line (g : Pattern R) (w : FitsWidth k d R s) (db : d≤b) (lk : l<4*k) :
    (g.grid w db).line l=strip w db g lk := by simp only [grid,dif_pos lk]

#print axioms Pattern.grid
end Rated
