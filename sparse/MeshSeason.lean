-- 每一有序余类对占一个等长时段。两种角色各处理一向，两个余类相同也不合并角色。
import sparse.MeshFlight
namespace Rated
open SlideCore SharedGrid SharedLine.Spot TimedDrain
variable {k b R s d i j t r u v x y l : Nat}
    {f : Plane k b} {m : Map} {e : Leg} {w : Nat → Nat}

structure Season (R : Nat) where
  first : Cell
  last : Cell
  a : inside R first
  z : inside R last

def Season.src (f : Season R) (r : Nat) := if r=0 then f.first else f.last
def Season.dst (f : Season R) (r : Nat) := if r=0 then f.last else f.first
theorem Season.srcOk (f : Season R) (r : Nat) : inside R (f.src r) := by
  unfold src;split <;> first | exact f.a | exact f.z
theorem Season.dstOk (f : Season R) (r : Nat) : inside R (f.dst r) := by
  unfold dst;split <;> first | exact f.a | exact f.z
theorem Season.swapped (f : Season R) (u : r<2) :
    f.src (1-r)=f.dst r ∧ f.dst (1-r)=f.src r := by
  rcases (show r=0 ∨ r=1 by omega) with a|a <;>subst r <;>exact ⟨rfl,rfl⟩

theorem peg_gap (ps : 24≤s) (i4 : i<4) (j4 : j<4)
    (eq : peg s u i=peg s v j+t) (near : t<4) : i=j ∧ t=0 := by
  have e : peg s v j+t=block s v (8+4*j+t) := by unfold peg block;omega
  have h := congrArg (fun y => y%s) eq
  dsimp only at h
  rw [e,peg,bmod (show 8+4*i<s by omega),bmod (show 8+4*j+t<s by omega)] at h
  omega

def fittedAxis (q : Mesh k b R s) (small : ∀ t, w t<R) : Axis k b where
  wire := fun _ t => peg s (w (t/2)) t
  size := by have := q.depth;omega
  apart := by
    intro r
    constructor
    · intro i _
      have := Nat.zero_le (w (i/2)*s)
      dsimp only [peg,block]
      omega
    intro i j i4 j4 eq
    have h := peg_gap q.pitch j4 i4 eq (by omega)
    omega
  distinct := by
    intro _ i j i4 j4 eq
    exact (peg_gap (v:=w (j/2)) (t:=0) q.pitch i4 j4 eq (by omega)).1
  away := fun _ _ t4 => q.room (small _) t4

def Season.plot (f : Season R) (q : Mesh k b R s) : Plane k b where
  h := fittedAxis (w:=fun r => (f.src r).1) q (fun r => (f.srcOk r).1)
  v := fittedAxis (w:=fun r => (f.dst r).2) q (fun r => (f.dstOk r).2)

theorem Season.covered (f : Season R) (q : Mesh k b R s) : Covered R s (f.plot q) :=
  ⟨fun _ _ _ => ⟨_,(f.srcOk _).1,rfl⟩,fun _ _ _ => ⟨_,(f.dstOk _).2,rfl⟩⟩

structure CargoArc where
  src : Cell
  dst : Cell
  role : Nat

def CargoArc.valid (a : CargoArc) (k : Nat) := inside k a.src ∧ inside k a.dst ∧ a.role<2
def CargoArc.left (a : CargoArc) (f : Season R) := f.src a.role
def CargoArc.right (a : CargoArc) (f : Season R) := f.dst a.role
def CargoArc.U (a : CargoArc) (f : Season R) (b s : Nat) := cornerAt b s a.src (a.left f)
def CargoArc.T (a : CargoArc) (f : Season R) (b s : Nat) := cornerAt b s a.dst (a.right f)
def CargoArc.Elbow (a : CargoArc) (f : Season R) (b s : Nat) :=
  cornerAt b s (a.src.1,a.dst.2) ((a.left f).1,(a.right f).2)
def CargoArc.row (a : CargoArc) (f : Season R) : Leg :=
  ⟨a.src.1,a.role,(a.left f).1,a.dst.2,a.src.2,(a.right f).2,(a.left f).2⟩
def CargoArc.col (a : CargoArc) (f : Season R) : Leg :=
  ⟨a.dst.2,a.role,(a.right f).2,a.src.1,a.dst.1,(a.left f).1,(a.right f).1⟩

variable {a : CargoArc}

theorem CargoArc.horizontal (ok : a.valid k) (f : Season R) : (a.row f).on k R :=
  ⟨ok.1.1,ok.2.2,(f.srcOk _).1,ok.2.1.2,ok.1.2,(f.dstOk _).2,(f.srcOk _).2⟩
theorem CargoArc.vertical (ok : a.valid k) (f : Season R) : (a.col f).on k R :=
  ⟨ok.2.1.2,ok.2.2,(f.dstOk _).2,ok.1.1,ok.2.1.1,(f.srcOk _).1,(f.dstOk _).1⟩

theorem CargoArc.close (ok : a.valid k) (f : Season R) (q : Mesh k b R s) :
    (a.col f).stop k (b-4) s - (a.col f).start k (b-4) s + 1 +
      ((a.row f).stop k b s - (a.row f).start k b s) ≤
      dist (a.U f b s) (a.T f b s) + 1 := by
  have x := (Leg.cross (b:=b) q.narrow (vertical ok f)).resolve_right (by omega)
  rw [(Leg.segment q.wide (horizontal ok f)).2.2.2.2.2]
  simp only [U,T,cornerAt,dist,norm,Leg.inlet,Leg.endpt,row,col] at x ⊢
  omega

#print axioms Season.covered
#print axioms CargoArc.close
end Rated
