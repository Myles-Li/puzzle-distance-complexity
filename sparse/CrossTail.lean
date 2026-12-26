-- 超几何上尾。起始偏差 d 与每次减半所需步长 x 分开选择。
import sparse.TailStep
namespace SampleFlux
open SharedLine (total total_mono total_const)
variable {n M u v d x c k t : Nat} {f : Bits} {F : Pool}

theorem halve_from (H : Uniform M n v F) (U : tally n f=u) (pos : 0<u*v)
    (base : u*v+n*d ≤ n*t) (secure : u*v ≤ n*(d*x)) :
    2*upper n M F f (t+x) ≤ upper n M F f t := by
  apply Nat.le_of_mul_le_mul_left _ pos
  have z := steps_up H U x base
  have h := Nat.mul_le_mul_right (upper n M F f (t+x)) secure
  rw [←Nat.mul_assoc n d x,Nat.mul_comm (n*d),Nat.mul_assoc x] at h
  rw [Nat.two_mul,Nat.mul_add]
  omega

theorem successive_halves (H : Uniform M n v F) (U : tally n f=u) (pos : 0<u*v)
    (base : u*v≤n*c) (secure : u*v≤n*(d*x)) (r : Nat) :
    2^r*upper n M F f (c+d+x*r) ≤ M := by
  induction r with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    refine Nat.le_trans (total_mono _ (g:=fun _ => 1) ?_) (by rw [total_const,Nat.mul_one];omega)
    intro a _;dsimp only;unfold right;split <;> omega
  | succ r ih =>
    have w : u*v+n*d≤n*(c+d+x*r) := by
      rw [Nat.mul_add,Nat.mul_add]
      exact Nat.le_trans (Nat.add_le_add_right base _) (Nat.le_add_right _ _)
    have e := halve_from H U pos w secure
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_succ,← Nat.add_assoc (c+d) (x*r) x]
    exact Nat.le_trans (Nat.mul_le_mul_left (2^r) e) ih

#print axioms successive_halves
end SampleFlux

namespace SampleFlux
open SharedLine (total total_mono total_const)
variable {n M u v c t R : Nat} {f : Bits} {F : Pool}

-- 粗层取 R 为每边大箱数，细层取 R=1。两种情形的尾概率均为 2^(-t²)。
theorem scale_halves (H : Uniform M n v F) (U : tally n f=u) (pos : 0<u*v)
    (base : u*v≤n*c) (cap : c≤2*t^12*(R*R)) :
    2^(t^2)*upper n M F f (c+3*t^7*R) ≤ M := by
  have form : 2*t^12*(R*R)=(2*t^7*R)*(t^5*R) := by
    rw [show (12:Nat)=7+5 from rfl,Nat.pow_add];ac_rfl
  rw [form] at cap
  have y := successive_halves H U pos base (Nat.le_trans base (Nat.mul_le_mul_left _ cap)) (t^2)
  have swap : t^5*R*t^2=t^7*R := by
    rw [show (7:Nat)=5+2 from rfl,Nat.pow_add];ac_rfl
  have plus : c+2*t^7*R+t^7*R=c+3*t^7*R := by
    rw [Nat.mul_assoc 2,Nat.mul_assoc 3];omega
  rw [swap,plus] at y
  exact y

#print axioms scale_halves
end SampleFlux
