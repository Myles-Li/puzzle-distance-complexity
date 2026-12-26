-- 虚位、压缩后偏远格和边界压平的损失。最后一项按每轴仅两个受影响的箱带求和。
import sparse.CrossSeats
import sparse.ScaleGap
namespace Ticket.Fold.Unit
open SlideCore SharedGrid Freight Rated
open Ticket.Scale (squared_gap close square_mul)
variable {n u : Nat}
namespace Big
theorem outer_gap (e : Big n u) :
    n*n≤(bins u*floorSide n u)*(bins u*floorSide n u)+20*u^28 := by
  have h := e.tight
  rw [e.whole,Nat.mul_add,Nat.mul_add] at h
  have p := e.fit
  rw [e.whole,Nat.mul_add] at p
  refine Nat.le_trans (squared_gap (y:=bins u*floorSide n u) (a:=5*bins u)
    (by omega) (by omega)) (Nat.add_le_add (Nat.le_refl _) ?_)
  refine Nat.le_trans (Nat.mul_le_mul_left _ e.upper) (Nat.le_of_eq ?_)
  rw [show u^28=bins u*u^20 from Nat.pow_add u 8 20,show 20=2*5*2 by decide]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem inner_gap (e : Big n u) :
    (bins u*floorSide n u)*(bins u*floorSide n u) ≤ N n u + 3*u^28 := by
  have cc : Reserve (res u)*Reserve (res u)≤base u := by
    have c : Reserve (res u)≤u^6 := by
      have z := Nat.mul_le_mul_right (res u) (show 48≤u^2 by have := e.large;have := e.unit_le (i:=2) (by decide);omega)
      rw [show u^2*res u=u^6 from (Nat.pow_add u 2 4).symm] at z
      unfold Reserve;have := e.rbig;have := e.large;omega
    exact Nat.le_trans (Nat.mul_le_mul c c)
      (by rw [←Nat.pow_add];exact e.raise (by decide))
  have z : floorSide n u*floorSide n u≤packets n u*(2*base u)+3*base u :=
    by have := e.limits.2.2.2;omega
  rw [square_mul,Nat.mul_comm (bins u*bins u),N_base]
  refine Nat.le_trans (Nat.mul_le_mul_right _ z) (Nat.le_of_eq ?_)
  rw [Nat.add_mul,Nat.mul_assoc 3]
  unfold base bins
  rw [←Nat.pow_add,←Nat.pow_add]

theorem slack (e : Big n u) : n*n-N n u≤23*u^28 := by
  have := e.inner_gap;have := e.outer_gap;omega

theorem near (e : Big n u) :
    Q n u≤min (Q n u) (nearCap (pitch n u)) + 26*pitch n u+1 := by
  apply close (by have := e.long;have := e.large;have := e.rbig;omega)
  apply times_le (Nat.mul_pos e.rpos e.rpos)
  rw [←square_mul]
  have d := Nat.le_of_lt e.cover
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) e.layout) (Nat.mul_le_mul d d)

theorem far (e : Big n u) :
    N n u-localCount (bins u) (res u) (pitch n u) (Q n u)≤53*u^32 := by
  have j : Q n u≤min (Q n u) (nearCap (pitch n u))+53*bins u := by
    have := e.near;have := e.pitch_hi;have := e.kpos;omega
  have a := Nat.mul_le_mul_right (bins u*bins u) (Nat.mul_le_mul_right (res u*res u) j)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 53,Nat.mul_assoc 53] at a
  have p : bins u*(res u*res u)*(bins u*bins u)=u^32 := by
    unfold bins
    unfold res;simp only [←Nat.pow_add]
  rw [p] at a
  change N n u ≤ localCount (bins u) (res u) (pitch n u) (Q n u)+53*u^32 at a
  omega

theorem spill (e : Big n u) :
    (N n u-localCount (bins u) (res u) (pitch n u) (Q n u))*(2*bulk n u)≤212*u^44 := by
  refine Nat.le_trans (Nat.mul_le_mul e.far (Nat.mul_le_mul_left 2 e.bulk_hi)) (Nat.le_of_eq ?_)
  rw [show u^44=u^32*base u from Nat.pow_add u 32 12,show 212=53*2*2 by decide]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem edge (e : Big n u) :
    Rated.Mixed.edgeTotal (bins u) (bulk n u) (res u) (Q n u)≤32*u^44 := by
  unfold Rated.Mixed.edgeTotal
  rw [Q_base]
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ e.limits.2.1)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 e.bulk_hi))) (Nat.le_of_eq ?_)
  have p : base u*base u*(bins u*base u)=u^44 := by
    unfold base bins;simp only [←Nat.pow_add]
  rw [←p,show 32=2*2*(4*2) by decide];ac_rfl

theorem damage (e : Big n u) :
    Rated.Mixed.Trip.allSpill (bins u) (bulk n u) (res u) (pitch n u) (Q n u)≤244*u^44 := by
  rw [show 244=32+212 by decide,Nat.add_mul]
  exact Nat.add_le_add e.edge e.spill

#print axioms damage
#print axioms slack
#print axioms spill
end Big
end Ticket.Fold.Unit


