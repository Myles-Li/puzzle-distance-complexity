-- 选 u = ⌊n^(1/17)⌋。所有分段只需整数的四则运算和二进制长度。
import sparse.AverageResult
namespace Ticket.Scale
open SlideCore SharedGrid Freight Rated
variable {n u i j x y z : Nat}

def start := 4194304
def bins (u : Nat) := u^8
def stages (u : Nat) := u^5
def base (u : Nat) := u^9
def bulk (n u : Nat) := (n-1)/bins u
def floorSide (n u : Nat) := bulk n u - 4
def pitch (n u : Nat) := floorSide n u/u
def packets (n u : Nat) :=
  (floorSide n u * floorSide n u - Reserve u * Reserve u)/(2*base u)
def Q (n u : Nat) := quantity u (stages u) (packets n u)
def N (n u : Nat) := quota (bins u) u (stages u) (packets n u)
def height (n : Nat) := n.log2+1
def high (u : Nat) := 100000*bins u
def minLoad (u : Nat) := u/4096
def ceilRoot (u : Nat) := 2*u^5
def ceiling (n u : Nat) := 3*packets n u/4

structure Big (n u : Nat) : Prop where
  size : start≤u
  lo : u^17≤n
  hi : n<(u+1)^17

theorem roots (n : Nat) : ∃ u, u^17≤n ∧ n<(u+1)^17 := by
  induction n with
  | zero => exact ⟨0,by decide⟩
  | succ n ih =>
    obtain ⟨u,l,h⟩ := ih
    by_cases e : n+1<(u+1)^17
    · exact ⟨u,by omega,e⟩
    refine ⟨u+1,by omega,?_⟩
    have q : 0<(u+1)^16 := Nat.pow_pos (by omega)
    have p := Nat.pow_le_pow_left (show u+1≤u+1+1 by omega) 16
    have y := Nat.mul_le_mul_right (u+1+1) p
    rw [Nat.mul_succ ((u+1)^16)] at y
    rw [show (17:Nat)=16+1 by decide,Nat.pow_succ] at h ⊢
    omega

theorem choose (lo : start^17≤n) : ∃ u, Big n u := by
  obtain ⟨u,l,h⟩ := roots n
  refine ⟨u,?_,l,h⟩
  by_cases e : u+1≤start
  · have := Nat.pow_le_pow_left e 17;omega
  omega

theorem ratio (hu : 100≤u) : (u+1)^17 ≤ 2*u^17 := by
  have r := Nat.pow_le_pow_left (show 100*(u+1)≤101*u by omega) 17
  rw [Nat.mul_pow,Nat.mul_pow] at r
  apply Nat.le_of_mul_le_mul_left _ (show 0<100^17 by decide)
  refine Nat.le_trans r (Nat.le_trans (Nat.mul_le_mul_right (u^17)
    (show 101^17≤100^17*2 by decide)) ?_)
  rw [Nat.mul_assoc]
  exact Nat.le_refl _


theorem bin_base (u : Nat) : bins u*base u=u^17 := (Nat.pow_add u 8 9).symm
theorem base_eq (u : Nat) : base u=bins u*u := Nat.pow_succ u 8
theorem burst_base (u : Nat) : bursts u (stages u)=base u := by
  rw [bursts,phases,stages,base,←Nat.pow_two u,←Nat.pow_add,←Nat.pow_add]

theorem unit (i : Nat) (p : 0<u) : 0<u^i := Nat.pow_pos p
theorem times_le (p : 0<x) (h : y*x≤z*x) : y≤z := by
  rw [Nat.mul_comm y x,Nat.mul_comm z x] at h
  exact Nat.le_of_mul_le_mul_left h p

namespace Big
variable (e : Big n u)
theorem large (e : Big n u) : 4194304≤u := e.size
theorem pos (e : Big n u) : 0<u := by have := e.large;omega
theorem kpos (e : Big n u) : 0<bins u := unit _ e.pos
theorem basepos (e : Big n u) : 0<base u := unit _ e.pos
theorem raise (e : Big n u) (ij : i≤j) : u^i≤u^j := Nat.pow_le_pow_right e.pos ij
theorem unit_le (e : Big n u) (ip : 1≤i) : u≤u^i := by
  simpa only [Nat.pow_one] using e.raise ip
theorem kbig (e : Big n u) : u≤bins u := e.unit_le (by decide)
theorem bbig (e : Big n u) : u≤base u := e.unit_le (by decide)
theorem nbig (e : Big n u) : 5≤n := by
  have := e.lo;have := e.unit_le (i:=17) (by decide);have := e.large;omega
theorem upper (e : Big n u) : n≤2*u^17 := Nat.le_trans (Nat.le_of_lt e.hi)
  (ratio (by have := e.large;omega))
theorem upper2 (e : Big n u) : n*n≤4*u^34 := by
  refine Nat.le_trans (Nat.mul_le_mul e.upper e.upper) (Nat.le_of_eq ?_)
  rw [←Nat.pow_two (2*u^17),Nat.mul_pow,←Nat.pow_mul]

theorem fit (e : Big n u) : bins u*bulk n u<n := by
  have a := Nat.mul_div_le (n-1) (bins u)
  have h := e.nbig
  unfold bulk;omega

theorem tight (e : Big n u) : n≤bins u*(bulk n u+1) := by
  have a := (Nat.div_lt_iff_lt_mul e.kpos).mp (Nat.lt_succ_self ((n-1)/bins u))
  rw [Nat.mul_comm]
  change n-1<(bulk n u+1)*bins u at a
  omega

theorem bulk_low (e : Big n u) : base u≤bulk n u+1 :=
  Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq (bin_base u))
    (Nat.le_trans e.lo e.tight)) e.kpos

theorem bulk_hi (e : Big n u) : bulk n u≤2*base u := by
  apply Nat.le_of_mul_le_mul_left _ e.kpos
  rw [Nat.mul_left_comm,bin_base]
  exact Nat.le_trans (Nat.le_of_lt e.fit) e.upper

theorem whole (e : Big n u) : bulk n u=floorSide n u+4 := by
  have := e.bulk_low;have := e.bbig;have := e.large
  unfold floorSide;omega

theorem side_low (e : Big n u) : base u≤floorSide n u+5 := by
  have := e.bulk_low;have := e.whole;omega

theorem side_hi (e : Big n u) : floorSide n u≤2*base u := by
  have := e.bulk_hi;have := e.whole;omega

#print axioms upper
end Big
end Ticket.Scale
