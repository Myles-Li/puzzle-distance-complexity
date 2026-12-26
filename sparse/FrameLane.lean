-- 多线展平后的分隔、兼容终点与局部度量。
import sparse.FrameAux
import sparse.GridCost
namespace Rated
open SlideCore SharedGrid RatedLine SharedLine.Spot TimedDrain
open SharedLine (Barrier Banded Spot coord)
variable {D n M N i x y z j l : Nat} {X d : Dest} {a : Spot}

theorem laneIx_code (D l x : Nat) : laneIx D l x=code D l x := by
  unfold laneIx code course oriented
  rw [show l%4%2=l%2 by omega]

theorem lane_strict (pos : 0<D) (lo : 0<i) (u : lane D i<l) : i≤l*D := by
  have h := (Nat.div_lt_iff_lt_mul pos).mp u
  omega

theorem lane_weak (pos : 0<D) (lo : i≤l*D) (nz : 0<i) : lane D i<l :=
  (Nat.div_lt_iff_lt_mul pos).mpr (by omega)

def Fleets (X d : Dest) (N M D : Nat) :=
  0<D ∧ Intervals (plain X) d N (M*D) ∧ ∀ j, j<N → lane D (X j)=lane D (d j)

theorem Fleets.barrier (z : Fleets X d N M D) (l : Nat) :
    Barrier X d N (l*D) := by
  intro i hi h
  have b := z.2.1 i hi
  have k := lane_weak z.1 h b.1
  rw [z.2.2 _ hi] at k
  exact lane_strict z.1 (Nat.lt_of_lt_of_le b.1 b.2.1) k

theorem Fleets.bands (z : Fleets X d N M D) : Banded X d N (M*D) D := by
  intro i _
  refine ⟨i/D*D,?_,?_,z.barrier _⟩ <;>
    have h := bmake i D <;> have := Nat.mod_lt i z.1 <;>unfold block at h <;>omega

theorem lane_range (pos : 0<D) (lo : 0<i) :
    lane D i*D<i ∧ i≤(lane D i+1)*D := by
  have h := code_bounds (lane D i) (offset_lt pos i)
  rw [code_offset pos lo] at h;exact h

theorem lane_filled (_pos : 0<D) (lo : l*D<i) (hi : i≤(l+1)*D) : lane D i=l := by
  have : 0<i := Nat.lt_of_le_of_lt (Nat.zero_le _) lo
  exact Nat.div_eq_of_lt_le (by omega : l*D≤i-1) (by omega : i-1<(l+1)*D)

theorem Fleets.span (z : Fleets X d N M D) (hj : j<N) (lo : X j≤i) (hi : i≤d j) :
    lane D i=lane D (d j) := by
  have u := z.2.1 _ hj
  have a := lane_range z.1 (show 0<X j from u.1)
  have b := lane_range z.1 (Nat.lt_of_lt_of_le u.1 u.2.1)
  rw [z.2.2 j hj] at a
  exact lane_filled z.1 (Nat.lt_of_lt_of_le a.1 lo) (Nat.le_trans hi b.2)

theorem Fleets.same (z : Fleets X d N M D) (hj : j<N)
    (comp : Compatible (plain X) d N (M*D) j a) : lane D (coord d a)=lane D (d j) := by
  have u := z.2.1 _ hj
  have a := lane_range z.1 (show 0<X j from u.1)
  rw [z.2.2 j hj] at a
  exact lane_filled z.1 (Nat.lt_of_lt_of_le a.1 comp.2.1) (comp.2.2 _ (z.barrier _) a.2)

structure Reach (D M : Nat) (m : Map) : Prop where
  lipschitz : ∀ i j, 0<i → i≤M*D → 0<j → j≤M*D → lane D i=lane D j →
    dist (m (wire i)) (m (wire j)) ≤ 2*((i-j)+(j-i))

theorem Reach.step {m : Map} (v : Reach D M m) (z : Fleets X d N M D)
    (hj : j<N) (lo : X j≤i) (hi : i<d j) : dist (m (wire i)) (m (wire (i+1))) ≤ 2 := by
  obtain ⟨lo0,_,hi0⟩ := z.2.1 _ hj
  change 0<X j at lo0
  have eq := (z.span hj lo (Nat.le_of_lt hi)).trans (z.span hj (by omega : X j≤i+1) hi).symm
  have h := v.lipschitz i (i+1) (by omega) (by omega) (by omega) (by omega) eq
  omega

#print axioms Fleets.same
#print axioms Reach.step
end Rated
