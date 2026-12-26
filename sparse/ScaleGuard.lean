-- 保护检验的余量。每一组的跨箱供给中心至少 n²u/512，端点保护中心至多 n²W/2。
import sparse.ScaleSlots
namespace Ticket.Scale
open SlideCore SharedGrid Freight Rated RatedLine
open Guide (supplyMean degreeMean Margins checks)
variable {n u x y z a c d w : Nat}

theorem low_product (h : x≤a*y) (k : z≤c*w) : x*z≤a*c*(y*w) := by
  refine Nat.le_trans (Nat.mul_le_mul h k) (Nat.le_of_eq ?_)
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem low_productL (a : Nat) (h : x≤c*y) : a*x≤c*(a*y) := by
  rw [Nat.mul_left_comm c];exact Nat.mul_le_mul_left _ h
theorem low_productR (a : Nat) (h : x≤c*y) : x*a≤c*(y*a) := by
  rw [←Nat.mul_assoc c];exact Nat.mul_le_mul_right _ h

theorem halves (u w : Nat) (h : u≤8*w) (s : 16≤u) : u≤32*(w/2) := by omega
theorem supply_power (u : Nat) :
    u*u*base u*(stages u*base u*(u*u)*bins u)=u^35 := by
  rw [base,stages,bins,←Nat.pow_two u]
  simp only [←Nat.pow_add]

theorem degree_form (n u : Nat) :
    degreeMean (bins u) u (stages u) (packets n u) = (packets n u/2)*N n u := by
  unfold degreeMean N quota seats
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

namespace Big
theorem load (e : Big n u) : u^35≤128*supplyMean (bins u) u (stages u) (packets n u) := by
  have h : base u≤4*(2*packets n u) := by have := e.limits.1;omega
  have low := low_productR (u*u) (low_productL (stages u) h)
  rw [←Nat.mul_assoc (stages u) 2] at low
  have y := low_productL (u*u)
    (halves _ _ e.limits.1 (by have := e.large;have := e.bbig;omega))
  rw [←supply_power]
  exact low_product y (low_productR (bins u) low)

theorem degree (e : Big n u) :
    2*degreeMean (bins u) u (stages u) (packets n u) ≤ (n*n)*packets n u := by
  rw [degree_form,←Nat.mul_assoc,Nat.mul_comm (n*n)]
  exact Nat.mul_le_mul (by omega) (by have := e.dummy;omega)

theorem margins (e : Big n u) :
    Margins n (bins u) u (stages u) (packets n u) (minLoad u) (ceiling n u) (minLoad u) := by
  have low := e.load
  have u35 := unit 35 e.pos
  have hi := e.limits.1
  have size := e.large
  have raw := e.bbig
  refine ⟨by omega,?_,?_,?_,?_⟩
  · rw [degree_form,N_base]
    exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos e.capacity (by omega))
      (Nat.mul_pos e.kpos e.kpos))
  · apply Nat.le_of_mul_le_mul_left _ (show 0<128 by omega)
    refine Nat.le_trans ?_ low
    have fr := Nat.mul_le_mul_left (n*n)
      (show 384*(minLoad u+minLoad u)≤u/4 by unfold minLoad;omega)
    have q := Nat.mul_le_mul e.upper2 (Nat.le_refl (u/4))
    have l := Nat.mul_le_mul_left (u^34) (show 4*(u/4)≤u by omega)
    rw [Nat.mul_left_comm (n*n) 384] at fr
    rw [Nat.mul_assoc 4] at q
    rw [Nat.mul_left_comm (u^34) 4] at l
    rw [show u^35=u^34*u from Nat.pow_succ u 34]
    omega
  · have b := Nat.mul_le_mul_left (n*n)
      (show 2*packets n u≤3*(ceiling n u+1) by unfold ceiling;omega)
    rw [Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 3] at b
    have := e.degree
    omega
  unfold ceiling minLoad;omega

theorem root (e : Big n u) : packets n u ≤ ceilRoot u*ceilRoot u := by
  have q : base u ≤ (u^5)*(u^5) := by rw [←Nat.pow_add];exact e.raise (by decide)
  rw [ceilRoot,square_mul]
  have := e.limits.2.1;omega

theorem levels (e : Big n u) : Sizes (bulk n u) (height n) (high u) (stages u)
    (minLoad u) (bins u) := by
  have p := e.nbig
  have a : bins u ≤ 2^height n := Nat.le_trans (e.raise (i:=8) (j:=17) (by decide))
    (Nat.le_trans e.lo (Nat.le_of_lt ((Nat.log2_lt (by omega : n≠0)).mp (Nat.lt_succ_self _))))
  refine ⟨by have := e.whole;omega,a,by unfold high;omega,?_,unit _ e.pos,
    Nat.le_trans (e.raise (by decide)) a⟩
  have z := Nat.mul_le_mul_left (bins u)
    (show 12*u≤100000*minLoad u by unfold minLoad;have := e.large;omega)
  rw [Nat.mul_left_comm _ 12,Nat.mul_left_comm _ 100000,←base_eq] at z
  rw [high,Nat.mul_assoc]
  have := e.bulk_hi;omega

#print axioms margins
#print axioms levels
end Big
end Ticket.Scale
