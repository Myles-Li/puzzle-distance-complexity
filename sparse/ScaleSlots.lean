-- 估计压缩边长、禁用格及按小段整除后的票额。乘积一律用正整数比较。
import sparse.ScaleStart
namespace Ticket.Scale
open SlideCore SharedGrid Freight Rated
variable {n u x y z a c d w : Nat}

theorem square_mul (x y : Nat) : (x*y)*(x*y)=(x*x)*(y*y) := by
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem packet_ratio (px : 16≤x) (e : x≤d+5) (a : 8*c≤x) (b : d≤2*x)
    (defn : w=(d*d-c*c)/(2*x)) :
    x≤8*w ∧ w≤2*x ∧ w*(2*x)+c*c≤d*d ∧ d*d≤w*(2*x)+c*c+2*x := by
  have den : 0<2*x := by omega
  have h : 2*x≤3*d := by omega
  have r := Nat.mul_le_mul h h
  rw [square_mul,square_mul] at r
  have s := Nat.mul_le_mul a a
  rw [square_mul] at s
  have t := Nat.mul_le_mul b b
  rw [square_mul] at t
  have cover := Nat.div_mul_le_self (d*d-c*c) (2*x)
  rw [←defn] at cover
  have fit := (Nat.div_lt_iff_lt_mul den).mp (show (d*d-c*c)/(2*x)<w+1 by omega)
  rw [Nat.add_mul,Nat.one_mul] at fit
  have v := Nat.mul_le_mul_right x px
  have l : x≤8*w := by
    apply times_le (show 0<x by omega)
    rw [Nat.mul_assoc]
    rw [Nat.mul_left_comm w 2] at fit
    omega
  have m : w≤2*x := by
    apply times_le (show 0<x by omega)
    rw [Nat.mul_assoc]
    rw [Nat.mul_left_comm w 2] at cover
    have := Nat.sub_le (d*d) (c*c)
    omega
  exact ⟨l,m,by omega,by omega⟩

namespace Big
theorem cover (e : Big n u) : floorSide n u < (pitch n u+1)*u :=
  (Nat.div_lt_iff_lt_mul e.pos).mp (Nat.lt_succ_self _)
theorem pack_fit (n u : Nat) : u*pitch n u ≤ floorSide n u := Nat.mul_div_le _ _
theorem pitch_hi (e : Big n u) : pitch n u≤2*bins u := by
  apply Nat.le_of_mul_le_mul_left _ e.pos
  rw [Nat.mul_left_comm,Nat.mul_comm u (bins u),←base_eq]
  exact Nat.le_trans (pack_fit _ _) e.side_hi

theorem pitch_lo (e : Big n u) : bins u≤pitch n u+6 := by
  apply times_le e.pos
  have := e.side_low
  rw [base_eq] at this
  have a := e.cover
  rw [Nat.add_mul,Nat.one_mul] at a
  have := e.large
  rw [Nat.add_mul];omega

theorem long (e : Big n u) : u≤pitch n u := by
  have z : u*u ≤ bins u := by rw [←Nat.pow_two];exact e.raise (by decide)
  have b := Nat.mul_le_mul_right u (show 2≤u by have := e.large;omega)
  have := e.large;have := e.pitch_lo;omega

theorem guard (e : Big n u) : 8*Reserve u≤base u := by
  have z : u*u ≤ base u := by rw [←Nat.pow_two];exact e.raise (by decide)
  have b := Nat.mul_le_mul_right u (show 400≤u by have := e.large;omega)
  have := e.large
  unfold Reserve;omega

theorem limits (e : Big n u) :
    base u≤8*packets n u ∧ packets n u≤2*base u ∧
    packets n u*(2*base u)+Reserve u*Reserve u≤floorSide n u*floorSide n u ∧
    floorSide n u*floorSide n u≤packets n u*(2*base u)+Reserve u*Reserve u+2*base u :=
  packet_ratio (by have := e.large;have := e.bbig;omega)
    e.side_low e.guard e.side_hi rfl

theorem capacity (e : Big n u) : 0<packets n u := by
  have := e.limits.1;have := e.bbig;have := e.large;omega

theorem Q_base (n u : Nat) : Q n u*(u*u)=packets n u*(2*base u) := by
  rw [←burst_base,bursts,phases,Q,quantity]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
theorem N_base (n u : Nat) : N n u=packets n u*(2*base u)*(bins u*bins u) := by
  rw [←Q_base];rfl

theorem layout (e : Big n u) : Q n u*(u*u)+Reserve u*Reserve u≤floorSide n u*floorSide n u := by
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
    Program n (bins u) (bulk n u) u (pitch n u) (packets n u) (stages u) := by
  have pitch24 : 24≤pitch n u := by have := e.long;have := e.large;omega
  have enough : floorSide n u≤(u+1)*pitch n u := by
    have z := e.cover
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (pitch n u) u] at z
    have := e.long
    rw [Nat.add_mul,Nat.one_mul];omega
  have pos : 0<N n u := by
    rw [N_base]
    exact Nat.mul_pos (Nat.mul_pos e.capacity (by have := e.basepos;omega))
      (Nat.mul_pos e.kpos e.kpos)
  exact ⟨⟨e.kpos,e.pos,unit _ e.pos,e.capacity⟩,
    ⟨e.kpos,e.pos,pitch24,pack_fit _ _⟩,e.fit,enough,e.layout,pos,e.dummy⟩

#print axioms program
end Big
end Ticket.Scale
