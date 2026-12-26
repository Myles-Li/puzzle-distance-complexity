-- 粗箱和微箱间距、保留区、两类真槽数量的精确不等式。
import sparse.CrossStart
namespace Ticket.Fold.Unit
open SlideCore SharedGrid Freight Rated
open Ticket.Scale (packet_ratio square_mul)
variable {n u x y z a c d w : Nat}
namespace Big
theorem cover (e : Big n u) : floorSide n u < (pitch n u+1)*res u :=
  (Nat.div_lt_iff_lt_mul e.rpos).mp (Nat.lt_succ_self _)
theorem pack_fit (n u : Nat) : res u*pitch n u ≤ floorSide n u := Nat.mul_div_le _ _
theorem pitch_hi (e : Big n u) : pitch n u≤2*bins u := by
  apply Nat.le_of_mul_le_mul_left _ e.rpos
  rw [Nat.mul_left_comm,Nat.mul_comm (res u) (bins u),←base_eq]
  exact Nat.le_trans (pack_fit _ _) e.side_hi

theorem pitch_lo (e : Big n u) : bins u≤pitch n u+6 := by
  apply times_le e.rpos
  have := e.side_low
  rw [base_eq] at this
  have a := e.cover
  rw [Nat.add_mul,Nat.one_mul] at a
  have := e.large;have := e.rbig
  rw [Nat.add_mul];omega

theorem long (e : Big n u) : res u≤pitch n u := by
  have z := double u
  have b := Nat.mul_le_mul_right (res u) (show 2≤res u by have := e.large;have := e.rbig;omega)
  have := e.rbig
  have := e.large;have := e.pitch_lo;omega

theorem guard (e : Big n u) : 8*Reserve (res u)≤base u := by
  have z : res u*res u ≤ base u := by rw [double];exact e.raise (by decide)
  have b := Nat.mul_le_mul_right (res u) (show 400≤res u by have := e.large;have := e.rbig;omega)
  have := e.rbig
  have := e.large
  unfold Reserve;omega

theorem limits (e : Big n u) :
    base u≤8*packets n u ∧ packets n u≤2*base u ∧
    packets n u*(2*base u)+Reserve (res u)*Reserve (res u)≤floorSide n u*floorSide n u ∧
    floorSide n u*floorSide n u≤packets n u*(2*base u)+Reserve (res u)*Reserve (res u)+2*base u :=
  packet_ratio (by have := e.large;have := e.bbig;omega)
    e.side_low e.guard e.side_hi rfl

theorem capacity (e : Big n u) : 0<packets n u := by
  have := e.limits.1;have := e.bbig;have := e.large;omega

theorem Q_base (n u : Nat) : Q n u*(res u*res u)=packets n u*(2*base u) := by
  rw [←cube,Q,quantity]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
theorem N_base (n u : Nat) : N n u=packets n u*(2*base u)*(bins u*bins u) := by
  rw [←Q_base];rfl

theorem layout (e : Big n u) : Q n u*(res u*res u)+Reserve (res u)*Reserve (res u)≤floorSide n u*floorSide n u := by
  rw [Q_base];exact e.limits.2.2.1

theorem dummy (e : Big n u) : N n u+3≤n*n := by
  have r : N n u≤(bins u*bulk n u)*(bins u*bulk n u) := by
    rw [N_base,square_mul,Nat.mul_comm (bins u*bins u)]
    have z : floorSide n u≤bulk n u := Nat.sub_le _ _
    exact Nat.mul_le_mul_right _ (Nat.le_trans
      (Nat.le_trans (Nat.le_add_right _ _) e.limits.2.2.1) (Nat.mul_le_mul z z))
  have fit := e.fit
  have m := Nat.mul_le_mul_right n (show bins u*bulk n u+1≤n from fit)
  rw [Nat.add_mul,Nat.one_mul] at m
  have t := Nat.mul_le_mul_left (bins u*bulk n u) (Nat.le_of_lt fit)
  have := e.nbig
  omega

theorem program (e : Big n u) :
    Program n (bins u) (bulk n u) (res u) (pitch n u) (packets n u) (stages u) := by
  have pitch24 : 24≤pitch n u := by have := e.long;have := e.large;have := e.rbig;omega
  have enough : floorSide n u≤(res u+1)*pitch n u := by
    have z := e.cover
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (pitch n u) (res u)] at z
    have := e.long
    rw [Nat.add_mul,Nat.one_mul];omega
  have pos : 0<N n u := by
    rw [N_base]
    exact Nat.mul_pos (Nat.mul_pos e.capacity (by have := e.basepos;omega))
      (Nat.mul_pos e.kpos e.kpos)
  have ratio : bulk n u≤2*res u*pitch n u := by
    have y := e.cover
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (pitch n u) (res u)] at y
    have high := Nat.mul_le_mul_left (res u) pitch24
    rw [Nat.mul_comm (res u) 24] at high
    have := e.whole;have := e.rpos
    rw [Nat.mul_assoc]
    omega
  exact ⟨⟨e.kpos,e.rpos,e.rpos,e.capacity⟩,
    ⟨⟨e.kpos,e.rpos,pitch24,pack_fit _ _⟩,e.fit,enough,e.layout,pos,e.dummy⟩,ratio⟩

#print axioms program
end Big
end Ticket.Fold.Unit


