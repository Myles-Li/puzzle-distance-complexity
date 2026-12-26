-- 把欧拉顶点嵌入压平的参考格，同一小段中的全部空格重启按微箱间距计。
import sparse.CrossView
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}

open Rated.Mixed
open Rated (Mesh)
variable {f : Cuts G Z}

noncomputable def front (f : Cuts G Z) (k J b s : Nat) (seq : Nat → Pin R) (i : Nat) :=
  home f (fun y => seq (y/J)) k b s (decode k R i)
noncomputable def back (f : Cuts G Z) (k J b s : Nat) (seq : Nat → Pin R) (i : Nat) :=
  home f (fun y => seq (y/J)) k b s (odd (decode k R i))

noncomputable def transfer (f : Cuts G Z) (k J b s : Nat) (seq : Nat → Pin R) (i j : Nat) :=
  if i<live k R G ∧ j<live k R G then
    dist (front f k J b s seq i) (back f k J b s seq j) else 0

theorem transfer_limit (f : Cuts G Z) (a : Mesh k b R s) (size : b≤2*R*s)
    (seq : Nat → Pin R) (g : Full k R G) (le : index f k R i≤arrival f k R j) :
    transfer f k J b s seq i j ≤ 6*s*(arrival f k R j-index f k R i) := by
  unfold transfer
  split
  · rename_i h
    obtain ⟨jm,hit⟩ := mate_at g h.2
    simp only [arrival,index,if_pos h.1,if_pos jm,hit] at le ⊢
    exact home_cost f _ a size (g.stub h.1) (odd_ok (g.stub h.2)) le
  exact Nat.zero_le _

namespace Tour
variable (w : Tour f k R N M) (seq : Nat → Pin R) (nj : 0<J) (groups : Z=P*J)

theorem fromFront (hi : i<N) (b s : Nat) :
    (w.trip seq nj groups).U b s i=front f k J b s seq (w.left i) := by
  simp only [front,home,labelAt,w.times i hi]
  rfl

theorem toBack (hi : i<N) (b s : Nat) :
    (w.trip seq nj groups).T b s i=back f k J b s seq (w.right i) := by
  have z : (decode k R (w.right i)).owner<2 := (w.stop_ok hi).2.1
  simp only [back,home,labelAt,odd,w.last i hi,Trip.T,trip,arc,fromSeat,toSeat,Arc.T,Arc.right,
    w.same i hi,stream]
  rcases (show (decode k R (w.right i)).owner=0 ∨ (decode k R (w.right i)).owner=1 by omega)
    with e|e <;> rw [e] <;>rfl

theorem lagSame (b s n : Nat) (hi : i<N) :
    (w.trip seq nj groups).lagCost b s n i =
      if i=0 then 2*n else transfer f k J b s seq (w.left (i-1)) (w.right i) := by
  unfold Trip.lagCost
  by_cases zero : i=0
  · simp [zero]
  have u := w.inLeft (i-1) (by omega)
  have z := w.inRight i hi
  have low := Nat.lt_of_lt_of_eq u w.size
  have high := Nat.lt_of_lt_of_eq z w.size
  rw [if_neg zero,if_neg zero,transfer,if_pos ⟨low,high⟩,
    w.fromFront seq nj groups (by omega : i-1<N),w.toBack seq nj groups hi]
end Tour

theorem planned (g : Full k R G) (fit : live k R G≤M) (root : Rooted f T U k R)
    (pairs : Paired T U src dst) (len : N=live k R G)
    (mesh : Mesh k b R s) (size : b≤2*R*s) (seq : Nat → Pin R) (nj : 0<J)
    (groups : Z=P*J) (n : Nat) :
    ∃ m : Manifest (stops f root g fit) src dst,
      total N (((routed len m pairs).trip seq nj groups).lagCost b s n) ≤
        2*n+6*s*priceCap k R Z := by
  obtain ⟨m,price⟩ := MultiMatch.plan pairs (stops f root g fit)
    (transfer f k J b s seq) (2*n) (6*s)
    (fun _ _ _ _ e => transfer_limit f mesh size seq g e)
  refine ⟨m,Nat.le_trans ?_ price⟩
  have cut := RatedLine.prefix_le (m.skip (transfer f k J b s seq) (2*n))
    (Nat.le_trans (Nat.le_of_eq len) fit)
  refine Nat.le_trans (total_mono N ?_) cut
  intro i hi
  exact Nat.le_of_eq ((routed len m pairs).lagSame seq nj groups b s n hi)

#print axioms planned
end Ticket.Fold

