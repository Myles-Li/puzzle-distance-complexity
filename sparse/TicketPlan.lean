-- 双端配平完成后按顶点秩单调重启，自动产生一次有界总代价的排程。
import sparse.TicketView
namespace Ticket
open SlideCore SharedGrid Freight MultiMatch Rated
open SharedLine (total total_change total_mono)
variable {k W G i j t x y r l M h K b s R N J P n : Nat}
    {T U : Tree M h} {a b' : Perm M}

def label (seq : Nat → Season R) (J t r : Nat) := (seq (t/J)).src r
def front (k W J b s : Nat) (seq : Nat → Season R) (i : Nat) :=
  terminal b s (label seq J) (decode k W i)
def backSide (k W J b s : Nat) (seq : Nat → Season R) (i : Nat) :=
  terminal b s (label seq J) (odd (decode k W i))
theorem label_ok (seq : Nat → Season R) (J t r : Nat) : inside R (label seq J t r) :=
  (seq (t/J)).srcOk _

namespace View
variable (v : View k W G N M) (seq : Nat → Season R) (nj : 0<J) (groups : G=P*J)

theorem fromFront (hi : i<N) (b s : Nat) :
    (v.trip seq nj groups).U b s i=front k W J b s seq (v.left i) := by
  unfold front terminal label
  rw [v.times i hi];rfl

theorem toBack (hi : i<N) (b s : Nat) :
    (v.trip seq nj groups).T b s i=backSide k W J b s seq (v.right i) := by
  unfold backSide terminal label
  simp only [odd,v.final i hi,((seq (clock k W J i)).swapped (v.stop_ok hi).2.1).1]
  change cornerAt b s (decode k W (v.right i)).cell
    ((seq (clock k W J i)).dst (decode k W (v.left i)).owner)=_
  rw [v.same i hi]
  exact congrArg _ ((seq (clock k W J i)).swapped (v.stop_ok hi).2.1).1.symm

theorem lagSame (b s n : Nat) (hi : i<N) :
    (v.trip seq nj groups).lagCost b s n i =
      if i=0 then 2*n else transfer k W G b s (label seq J) (v.left (i-1)) (v.right i) := by
  unfold Trip.lagCost
  by_cases zero : i=0
  · simp [zero]
  have u := v.inLeft (i-1) (by omega)
  have z := v.inRight i hi
  have low := Nat.lt_of_lt_of_eq u v.size
  have high := Nat.lt_of_lt_of_eq z v.size
  rw [if_neg zero,if_neg zero,transfer,if_pos ⟨low,high⟩,
    v.fromFront seq nj groups (by omega : i-1<N),v.toBack seq nj groups hi]
  rfl

end View

theorem planned (g : Full k W G) (fit : live k W G≤M) (root : Rooted T U k W G)
    (pairs : Paired T U a b') (len : N=live k W G)
    (mesh : Mesh k b R s) (seq : Nat → Season R) (nj : 0<J) (groups : G=P*J) (n : Nat) :
    ∃ m : Manifest (root.stops g fit) a b',
      total N (((orderView len m pairs).trip seq nj groups).lagCost b s n) ≤
        2*n+3*b*cap k G := by
  obtain ⟨m,price⟩ := MultiMatch.plan pairs (root.stops g fit)
    (transfer k W G b s (label seq J)) (2*n) (3*b)
    (fun _ _ _ _ e => transfer_limit mesh (label_ok _ _) g e)
  refine ⟨m,Nat.le_trans ?_ price⟩
  have cut := RatedLine.prefix_le (m.skip (transfer k W G b s (label seq J)) (2*n))
    (Nat.le_trans (Nat.le_of_eq len) fit)
  refine Nat.le_trans (total_mono N ?_) cut
  intro i hi
  exact Nat.le_of_eq ((orderView len m pairs).lagSame seq nj groups b s n hi)

#print axioms planned
end Ticket
