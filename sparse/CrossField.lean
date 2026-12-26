-- 在两轴压缩后组合实体格。普通槽保留原来的坐标、避让性质与稳定费用。
import sparse.CrossPlane
namespace Rated.Mixed
open SlideCore SharedGrid SharedLine.Spot TimedDrain
open SharedLine (total total_mono total_change total_const)
variable {k b n N D R s h J H P i j l t r x y a c d : Nat} {p f : Plane k b}
  {z : SlotPlan k b N} {u v : Bool} {X Y : Dest} {m : Map}


def source (N L i : Nat) := decide (i≤N+L)
def lineIx (N L i : Nat) := if i≤N+L then i-N else i-(N+L)

noncomputable def field (z : SlotPlan k b N) (p : Plane k b) (n i : Nat) :=
  if i≤N then z.draw p n i else point p (source N (thinSize k b) i) (lineIx N (thinSize k b) i)

theorem lineIx_bounds (li : N<i) (hi : i<supportSize N D D) :
    0<lineIx N D i ∧ lineIx N D i≤D := by unfold lineIx;unfold supportSize at hi;split <;> omega

theorem lineIx_one (li : N<i) (lj : N<j)
    (ix : lineIx N D i=lineIx N D j) (same : source N D i=source N D j) : i=j := by
  simp only [source,decide_eq_decide] at same
  unfold lineIx at ix
  split at ix <;> split at ix <;>omega

theorem left_point (z : SlotPlan k b N) (p : Plane k b) (n : Nat)
    (li : 0<i) (hi : i≤thinSize k b) :
    field z p n (N+i)=point p true i := by
  have h : N+i≤N+thinSize k b := by omega
  simp only [field,if_neg (by omega : ¬N+i≤N),lineIx,if_pos h,Nat.add_sub_cancel_left,
    source,decide_eq_true h]

theorem right_point (z : SlotPlan k b N) (p : Plane k b) (n : Nat) (li : 0<i) :
    field z p n (N+thinSize k b+i)=point p false i := by
  have h : ¬ N+thinSize k b+i≤N+thinSize k b := by omega
  simp only [field,if_neg (by omega : ¬N+thinSize k b+i≤N),lineIx,if_neg h,Nat.add_sub_cancel_left,
    source,decide_eq_false h]

theorem outside (fit : k*b<n) (z : SlotPlan k b N) (p : Plane k b)
    (hi : i≤N) (lj : 0<j) (hj : j≤thinSize k b) (u : Bool) :
    z.draw p n i ≠ point p u j := by
  intro eq
  by_cases zero : i=0
  · have a := point_in p u lj hj
    rw [←eq,zero,SlotPlan.corner] at a
    simp only [inside,corner] at a
    omega
  rw [z.ordinary p (by omega) hi] at eq
  simp only [point] at eq
  split at eq <;>simp only [Prod.mk.injEq] at eq
  · exact p.h.avoid _ _ (by omega) eq.1
  exact p.v.avoid _ _ (by omega) eq.2

theorem frame (q : Mesh k b R s) (fit : k*b<n) (ok : Secured s z) (cv : Covered R s p) :
    Frame n N (thinSize k b) (thinSize k b) (clearSquare k b R s) (field z p n) := by
  have base := q.frame fit ok cv
  have lt (i) (hi : i≤N) : i<supportSize N (full k b) (thinSize k b) := by unfold supportSize;omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [field]
    split
    · rename_i g;exact base.good.valid _ (lt _ g)
    rename_i g
    obtain ⟨a,c⟩ := lineIx_bounds (by omega : N<i) hi
    have z := point_in p (source N (thinSize k b) i) a c
    exact ⟨Nat.lt_trans z.1 fit,Nat.lt_trans z.2 fit⟩
  · intro i j hi hj eq
    unfold field at eq
    split at eq <;> split at eq
    · exact base.good.inj _ _ (lt _ (by omega)) (lt _ (by omega)) eq
    · obtain ⟨a,c⟩ := lineIx_bounds (by omega : N<j) hj
      exact False.elim (outside fit z p (by omega : i≤N) a c _ eq)
    · obtain ⟨a,c⟩ := lineIx_bounds (by omega : N<i) hi
      exact False.elim (outside fit z p (by omega : j≤N) a c _ eq.symm)
    obtain ⟨a,c⟩ := lineIx_bounds (by omega : N<i) hi
    obtain ⟨u,v⟩ := lineIx_bounds (by omega : N<j) hj
    obtain ⟨e,r⟩ := point_one a c u v eq
    exact lineIx_one (by omega) (by omega) e r
  intro i hi
  rw [field]
  split
  · rename_i g;exact base.free _ (lt _ g)
  obtain ⟨a,c⟩ := lineIx_bounds (by omega : N<i) hi
  exact point_free q cv _ a c

theorem field_cost (z : SlotPlan k b N) (p f : Plane k b) (n : Nat) :
    ExactShift.cost (supportSize N (thinSize k b) (thinSize k b)) (field z p n) (field z f n) ≤
      (N+1)*8+(thinSize k b+thinSize k b)*(b+4) := by
  apply frame_cost
  · intro i hi
    simp only [field,if_pos hi]
    exact z.stable _ _ hi
  intro i li _
  simp only [field,if_neg (Nat.not_le.mpr li)]
  exact point_cost _ _ _ _

#print axioms field_cost
#print axioms frame
end Rated.Mixed

