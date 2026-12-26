-- 真实余量和局部槽的偏远余量。关键是整除的损失在向上取整前只支付一次。
import sparse.ScaleTail
namespace Ticket.Scale
open SlideCore SharedGrid Freight Rated RatedLine
variable {n u x y a b m d s q : Nat}

theorem squared_gap (fit : y≤x) (gap : x≤y+a) : x*x≤y*y+2*a*x := by
  have p := Nat.mul_le_mul_right x gap
  rw [Nat.add_mul,Nat.mul_comm y x] at p
  have r := Nat.mul_le_mul_right y gap
  rw [Nat.add_mul] at r
  have s := Nat.mul_le_mul_left a fit
  rw [Nat.mul_assoc];omega

theorem close (h : 24≤s) (lim : q≤(s+1)*(s+1)) :
    q≤min q (nearCap s) + 26*s+1 := by
  have e : nearCap s+24*s=s*s := by
    rw [nearCap,←Nat.add_mul,Nat.sub_add_cancel h]
  rw [Nat.add_mul,Nat.one_mul] at lim
  rw [Nat.mul_add,Nat.mul_one] at lim
  by_cases g : q≤nearCap s
  · rw [Nat.min_eq_left g];omega
  rw [Nat.min_eq_right (by omega)];omega

namespace Big
theorem outer_gap (e : Big n u) :
    n*n≤(bins u*floorSide n u)*(bins u*floorSide n u)+20*u^25 := by
  have h := e.tight
  rw [e.whole,Nat.mul_add,Nat.mul_add] at h
  have p := e.fit
  rw [e.whole,Nat.mul_add] at p
  refine Nat.le_trans (squared_gap (y:=bins u*floorSide n u) (a:=5*bins u)
    (by omega) (by omega)) (Nat.add_le_add (Nat.le_refl _) ?_)
  refine Nat.le_trans (Nat.mul_le_mul_left _ e.upper) (Nat.le_of_eq ?_)
  rw [show u^25=bins u*u^17 from Nat.pow_add u 8 17,show 20=2*5*2 by decide]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem inner_gap (e : Big n u) :
    (bins u*floorSide n u)*(bins u*floorSide n u) ≤ N n u + 3*u^25 := by
  have cc : Reserve u*Reserve u≤base u := by
    have c : Reserve u≤u^4 := by
      have j : u*u≤u^4 := by rw [←Nat.pow_two];exact e.raise (by decide)
      have z := Nat.mul_le_mul_right u (show 48≤u by have := e.large;omega)
      unfold Reserve;have := e.large;omega
    exact Nat.le_trans (Nat.mul_le_mul c c)
      (by rw [←Nat.pow_add];exact e.raise (by decide))
  have z : floorSide n u*floorSide n u≤packets n u*(2*base u)+3*base u :=
    by have := e.limits.2.2.2;omega
  rw [square_mul,Nat.mul_comm (bins u*bins u),N_base]
  refine Nat.le_trans (Nat.mul_le_mul_right _ z) (Nat.le_of_eq ?_)
  rw [Nat.add_mul,Nat.mul_assoc 3]
  unfold base bins
  rw [←Nat.pow_add,←Nat.pow_add]

theorem slack (e : Big n u) : n*n-N n u≤23*u^25 := by
  have := e.inner_gap;have := e.outer_gap;omega

theorem near (e : Big n u) :
    Q n u≤min (Q n u) (nearCap (pitch n u)) + 26*pitch n u+1 := by
  apply close (by have := e.long;have := e.large;omega)
  apply times_le (Nat.mul_pos e.pos e.pos)
  rw [←square_mul]
  have d := Nat.le_of_lt e.cover
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) e.layout) (Nat.mul_le_mul d d)

theorem far (e : Big n u) :
    N n u-localCount (bins u) u (pitch n u) (Q n u)≤53*u^26 := by
  have j : Q n u≤min (Q n u) (nearCap (pitch n u))+53*bins u := by
    have := e.near;have := e.pitch_hi;have := e.kpos;omega
  have a := Nat.mul_le_mul_right (bins u*bins u) (Nat.mul_le_mul_right (u*u) j)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 53,Nat.mul_assoc 53] at a
  have p : bins u*(u*u)*(bins u*bins u)=u^26 := by
    unfold bins
    rw [←Nat.pow_two u,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  rw [p] at a
  change N n u ≤ localCount (bins u) u (pitch n u) (Q n u)+53*u^26 at a
  omega

theorem spill (e : Big n u) :
    Trip.allSpill (bins u) (bulk n u) u (pitch n u) (Q n u)≤212*u^35 := by
  refine Nat.le_trans (Nat.mul_le_mul e.far (Nat.mul_le_mul_left 2 e.bulk_hi)) (Nat.le_of_eq ?_)
  rw [show u^35=u^26*base u from Nat.pow_add u 26 9,show 212=53*2*2 by decide]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

#print axioms slack
#print axioms spill
end Big
end Ticket.Scale
