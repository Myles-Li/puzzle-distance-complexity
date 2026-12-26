-- 欧拉顶点按小段、行、列、角色分层，行之间留出回绕的秩差。
import sparse.TicketBase
namespace Ticket
open SlideCore SharedGrid Freight MultiMatch
variable {k W G i j t x y r l M h K : Nat} {T U : Tree M h} {a b : Perm M} {q p : Stub}

def jumpRow (k : Nat) := 4*k
def gap (k : Nat) := k*jumpRow k
def stride (k : Nat) := 2*gap k
def cap (k G : Nat) := G*stride k
def Stub.localRank (q : Stub) (k : Nat) := block (jumpRow k) q.cell.1 (2*q.cell.2+q.owner)
def Stub.rank (q : Stub) (k : Nat) := block (stride k) q.burst (q.localRank k)
def rank (k W G i : Nat) := if i<live k W G then (decode k W i).rank k else cap k G
def recv (k W G i : Nat) := rank k W G (mate k W G i)
def stamp (k W G i : Nat) := if i<live k W G then (decode k W i).burst else G
def grp (k W G i : Nat) :=
  if i<live k W G then block 2 (decode k W i).burst (decode k W i).owner else G*2

theorem gap_pos (pk : 0<k) : 4*k≤gap k := by
  have u := Nat.mul_le_mul_right (jumpRow k) pk
  rw [Nat.one_mul] at u
  exact u

theorem Stub.lt (v : q.valid k W G) : q.localRank k<gap k := by
  obtain ⟨_,o,_,r,c⟩ := v
  exact bgrow r (by unfold jumpRow;omega)
theorem Stub.rank_cap (v : q.valid k W G) : q.rank k<cap k G := by
  have := Stub.lt v
  exact bgrow v.1 (by unfold stride;omega)

theorem Stub.top (v : q.valid k W G) (_u : p.valid k W G) (lt : q.burst<p.burst) :
    q.rank k+gap k≤p.rank k := by
  have z := Nat.mul_le_mul_right (stride k) lt
  rw [Nat.succ_mul] at z
  have := Stub.lt v
  unfold rank block
  have := Nat.zero_le (p.localRank k)
  change q.burst*stride k+2*gap k≤p.burst*stride k at z
  omega

theorem Full.capBound (g : Full k W G) (i) : rank k W G i≤cap k G := by
  unfold rank;split
  · rename_i hi;exact Nat.le_of_lt (Stub.rank_cap (g.stub hi))
  omega

theorem Full.earlier (g : Full k W G) (ord : rank k W G i≤rank k W G j) :
    stamp k W G i≤stamp k W G j := by
  by_cases a : j<live k W G
  · have small := Stub.rank_cap (g.stub a)
    rw [rank,rank,if_pos a] at ord
    split at ord
    · rename_i e
      rw [stamp,stamp,if_pos e,if_pos a]
      by_cases t : (decode k W j).burst<(decode k W i).burst
      · have := Stub.top (g.stub a) (g.stub e) t
        have := gap_pos g.kpos
        have := g.kpos
        omega
      omega
    omega
  rw [stamp,stamp,if_neg a]
  split
  · rename_i t;exact Nat.le_of_lt (g.stub t).1
  omega

theorem Full.stamped (g : Full k W G) (i : Nat) :
    stamp k W G (mate k W G i)=stamp k W G i := by
  by_cases small : i<live k W G
  · obtain ⟨h,z⟩ := mate_at g small
    rw [stamp,stamp,if_pos h,if_pos small,z];rfl
  simp only [mate,if_neg small]

theorem Full.order (g : Full k W G) (M : Nat) : Ordered M (stamp k W G) := by
  intro i j ij _
  by_cases hj : j<live k W G
  · have hi := Nat.lt_of_le_of_lt ij hj
    rw [stamp,stamp,if_pos hi,if_pos hj]
    change i/(batch k W)≤j/(batch k W)
    apply Nat.le_of_not_gt
    intro bad
    have less := (Nat.div_lt_iff_lt_mul g.batchPos).mp bad
    have rem := bmake i (batch k W)
    unfold block at rem
    have := Nat.zero_le (i%(batch k W))
    omega
  rw [stamp,stamp,if_neg hj]
  split
  · rename_i t;exact Nat.le_of_lt (g.stub t).1
  omega

theorem Full.closed (g : Full k W G) (fit : live k W G≤M) :
    Euler.Closed M (rank k W G) (recv k W G) :=
  fun z => ((mates g fit).total_eq (Euler.occurs (rank k W G) z)).symm

theorem Full.stamp_lt (g : Full k W G) : stamp k W G i<G ↔ i<live k W G := by
  unfold stamp
  split
  · rename_i a;exact iff_of_true (g.stub a).1 a
  omega

theorem Full.grp_code (g : Full k W G) (i : Nat) :
    grp k W G i/2=stamp k W G i := by
  unfold grp stamp
  split
  · rename_i a;exact bdiv (g.stub a).2.1 _
  omega

structure Rooted (T U : Tree M h) (k W G : Nat) : Prop where
  equal : ∀ x y, x<M → y<M → T.seat 0 x=U.seat 0 y → grp k W G x=grp k W G y

def Rooted.stops (u : Rooted T U k W G) (g : Full k W G) (fit : live k W G≤M) :
    Stops T U (cap k G) where
  time := stamp k W G
  src := rank k W G
  dst := recv k W G
  order := g.order _
  closed := g.closed fit
  bounded := fun _ _ => g.capBound _
  shared := by
    intro i j hi hj eq
    rw [←g.grp_code i,←g.grp_code j,u.equal _ _ hi hj eq]
  monotone := by
    intro i j _ _ e
    exact (g.stamped j) ▸ g.earlier (i:=i) (j:=mate k W G j) e

#print axioms Rooted.stops
end Ticket
