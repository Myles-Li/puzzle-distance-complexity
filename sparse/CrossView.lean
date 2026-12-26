-- 实票双射按合并小段分组。欧拉秩顺序确定每件货物的真实位置和方向。
import sparse.CrossJump
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}

open Rated.Mixed
variable {f : Cuts G Z} {g : Full k R G} {root : Rooted f T U k R} {fit : live k R G≤M}

structure Tour (f : Cuts G Z) (k R N M : Nat) where
  data : Full k R G
  size : N=live k R G
  space : N≤M
  left : Perm M
  right : Perm M
  inLeft : ∀ i, i<N → left i<N
  inRight : ∀ i, i<N → right i<N
  times : ∀ i, i<N → f.part (decode k R (left i)).burst=f.part (i/(batch k R))
  last : ∀ i, i<N → f.part (decode k R (right i)).burst=f.part (i/(batch k R))
  same : ∀ i, i<N → (decode k R (left i)).owner=(decode k R (right i)).owner

theorem keep (len : N=live k R G) (hi : i<N) (eq : date f k R j=date f k R i) :
    j<N ∧ f.part (decode k R j).burst=f.part (i/(batch k R)) := by
  subst N
  have h := (date_live f i).mpr hi
  have jh := (date_live f j).mp (show date f k R j<Z by rw [eq];exact h)
  rw [date,date,stamp,stamp,if_pos jh,if_pos hi] at eq
  exact ⟨jh,eq⟩

noncomputable def routed (len : N=live k R G) (m : Manifest (stops f root g fit) src dst)
    (pair : Paired T U src dst) : Tour f k R N M where
  data := g
  size := len
  space := Nat.le_trans (Nat.le_of_eq len) fit
  left := m.starts
  right := m.ends
  inLeft := fun _ hi => (keep (f:=f) len hi (m.routed _ (by omega)).1).1
  inRight := fun _ hi => (keep (f:=f) len hi (m.routed _ (by omega)).2).1
  times := fun _ hi => (keep (f:=f) len hi (m.routed _ (by omega)).1).2
  last := fun _ hi => (keep (f:=f) len hi (m.routed _ (by omega)).2).2
  same := by
    intro i hi
    have im : i<M := by omega
    have l := (keep (f:=f) (i:=i) (j:=m.starts i) len hi (m.routed _ im).1).1
    have r := (keep (f:=f) (i:=i) (j:=m.ends i) len hi (m.routed _ im).2).1
    rw [len] at l r
    have e := root.equal _ _ (m.starts.valid _ im) (m.ends.valid _ im) (m.common pair _ im)
    rw [group,group,if_pos l,if_pos r] at e
    have pr := congrArg (fun t => t%2) e
    simpa only [bmod (g.stub l).2.1,bmod (g.stub r).2.1] using pr

namespace Tour
variable (w : Tour f k R N M)
def fromSeat (i : Nat) := decode k R (w.left i)
def toSeat (i : Nat) := decode k R (w.right i)
def arc (i : Nat) : Arc :=
  ⟨(w.fromSeat i).cell,(w.toSeat i).cell,(w.fromSeat i).owner,
    (w.fromSeat i).serial,(w.toSeat i).serial⟩

theorem start_ok (hi : i<N) : (w.fromSeat i).valid k R G :=
  w.data.stub (Nat.lt_of_lt_of_eq (w.inLeft _ hi) w.size)
theorem stop_ok (hi : i<N) : (w.toSeat i).valid k R G :=
  w.data.stub (Nat.lt_of_lt_of_eq (w.inRight _ hi) w.size)
theorem valid (hi : i<N) : (w.arc i).valid k R :=
  ⟨(w.start_ok hi).2.2.2,(w.stop_ok hi).2.2.2,(w.start_ok hi).2.1,
    (w.start_ok hi).2.2.1,(w.stop_ok hi).2.2.1⟩

noncomputable def stream (f : Cuts G Z) (k R J i : Nat) := f.part (i/(batch k R))/J
noncomputable def trip (seq : Nat → Pin R) (nj : 0<J) (groups : Z=P*J) : Trip k R N P where
  arc := w.arc
  seq := seq
  time := stream f k R J
  valid := fun _ hi => w.valid hi
  bound := by
    intro i hi
    have e := (f.inside (w.start_ok hi).1).1
    rw [fromSeat,w.times _ hi] at e
    exact (Nat.div_lt_iff_lt_mul nj).mpr (Nat.lt_of_lt_of_eq e groups)
  up := fun _ _ => divide_mono nj (f.mono (divide_mono w.data.batchPos (Nat.le_add_right _ _)))
  last := by
    have p := w.data.batchPos
    have m : N=block (batch k R) G 0 := by rw [w.size,live,block,Nat.add_zero]
    rw [stream,m,bdiv p,Cuts.part,dif_neg (Nat.lt_irrefl _),groups]
    have e : P*J=block J P 0 := by rw [block,Nat.add_zero]
    rw [e,bdiv nj];omega

#print axioms trip
end Tour
end Ticket.Fold

