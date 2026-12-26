-- 只留下欧拉排程所需的位次性质，和匹配树的层数、标签实现解耦。
import sparse.TicketCost
namespace Ticket
open SlideCore SharedGrid Freight MultiMatch Rated
variable {k W G i j t x y r l M h K b s R N J P : Nat}
    {T U : Tree M h} {a b' : Perm M} {q p : Stub} {f : Full k W G}
    {root : Rooted T U k W G} {fit : live k W G≤M}

structure View (k W G N M : Nat) where
  data : Full k W G
  size : N=live k W G
  space : N≤M
  left : Perm M
  right : Perm M
  inLeft : ∀ i, i<N → left i<N
  inRight : ∀ i, i<N → right i<N
  times : ∀ i, i<N → (decode k W (left i)).burst=i/(batch k W)
  final : ∀ i, i<N → (decode k W (right i)).burst=i/(batch k W)
  same : ∀ i, i<N → (decode k W (left i)).owner=(decode k W (right i)).owner

theorem keep (g : Full k W G) (len : N=live k W G) (hi : i<N)
    (eq : stamp k W G j=stamp k W G i) :
    j<N ∧ (decode k W j).burst=i/(batch k W) := by
  subst N
  have h := g.stamp_lt.mpr hi
  have jh := g.stamp_lt.mp (show stamp k W G j<G by rw [eq];exact h)
  rw [stamp,stamp,if_pos jh,if_pos hi] at eq
  exact ⟨jh,eq⟩

def orderView (len : N=live k W G) (m : Manifest (root.stops f fit) a b')
    (p : Paired T U a b') : View k W G N M where
  data := f
  size := len
  space := Nat.le_trans (Nat.le_of_eq len) fit
  left := m.starts
  right := m.ends
  inLeft := fun _ hi => (keep f len hi (m.routed _ (by omega)).1).1
  inRight := fun _ hi => (keep f len hi (m.routed _ (by omega)).2).1
  times := fun _ hi => (keep f len hi (m.routed _ (by omega)).1).2
  final := fun _ hi => (keep f len hi (m.routed _ (by omega)).2).2
  same := by
    intro i hi
    have im : i<M := by omega
    have l := (keep f len hi (m.routed _ im).1).1
    have r := (keep f len hi (m.routed _ im).2).1
    rw [len] at l r
    have e := root.equal _ _ (m.starts.valid _ im) (m.ends.valid _ im) (m.common p _ im)
    rw [grp,grp,if_pos l,if_pos r] at e
    have pr := congrArg (fun t => t%2) e
    simpa only [bmod (f.stub l).2.1,bmod (f.stub r).2.1] using pr

namespace View
variable (v : View k W G N M)
def fromSeat (i : Nat) := decode k W (v.left i)
def toSeat (i : Nat) := decode k W (v.right i)
def arc (i : Nat) : CargoArc := ⟨(v.fromSeat i).cell,(v.toSeat i).cell,(v.fromSeat i).owner⟩

theorem start_ok (hi : i<N) : (v.fromSeat i).valid k W G :=
  v.data.stub (Nat.lt_of_lt_of_eq (v.inLeft _ hi) v.size)
theorem stop_ok (hi : i<N) : (v.toSeat i).valid k W G :=
  v.data.stub (Nat.lt_of_lt_of_eq (v.inRight _ hi) v.size)
theorem valid (hi : i<N) : (v.arc i).valid k :=
  ⟨(v.start_ok hi).2.2.2,(v.stop_ok hi).2.2.2,(v.start_ok hi).2.1⟩

def clock (k W J i : Nat) := i/(batch k W)/J

end View

theorem divide_mono {x i j : Nat} (p : 0<x) (e : i≤j) : i/x≤j/x := by
  clear fit root f
  apply Nat.le_of_not_gt
  intro bad
  have s := (Nat.div_lt_iff_lt_mul p).mp bad
  have d := bmake i x
  have := Nat.zero_le (i%x)
  unfold block at d
  omega

namespace View
variable (v : View k W G N M)

def trip (seq : Nat → Season R) (nj : 0<J) (groups : G=P*J) : Trip k R N P where
  arc := v.arc
  seq := seq
  time := clock k W J
  valid := fun _ hi => v.valid hi
  bound := by
    intro i hi
    have e := (v.start_ok hi).1
    change (decode k W (v.left i)).burst<G at e
    rw [v.times _ hi,groups] at e
    exact (Nat.div_lt_iff_lt_mul nj).mpr e
  up := fun _ _ => divide_mono nj (divide_mono v.data.batchPos (Nat.le_add_right _ _))
  last := by
    have p := v.data.batchPos
    have m : N=block (batch k W) G 0 := by rw [v.size,live,block,Nat.add_zero]
    change N/(batch k W)/J≤P
    rw [m,bdiv p,groups]
    have e : P*J=block J P 0 := by rw [block,Nat.add_zero]
    rw [e,bdiv nj];omega

#print axioms trip
end View
end Ticket
