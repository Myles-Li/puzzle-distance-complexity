-- 逐格交换的向上尾界。每经过 D 个格至少再减半一次，只需 n*D²≥uv。
import sparse.AverageCover
namespace SampleFlux
open SharedLine (total total_mono total_add total_mul total_const total_change)
variable {n M u v i j x t y r a b d c k : Nat} {f : Bits} {F : Pool}

theorem step_up (H : Uniform M n v F) (U : tally n f=u) (t : Nat) :
    n*(t+1)*upper n M F f (t+1) ≤ u*v*upper n M F f t := by
  let X := found n F f
  have z : total M (fun a => n*(t+1)*right (t+1) (X a) +
          up u v (X a)*right (t+1) (X a+1)) ≤
      total M (fun a => u*v*right t (X a) +
          down n u v (X a)*right (t+1) (X a)) := by
    apply total_mono
    intro a ha
    by_cases h : t+1≤X a
    · have q := Nat.mul_le_mul_left n h
      have g : down n u v (X a)+u*v=up u v (X a)+n*(X a) := identity H U _ ha
      have d : t≤X a := by omega
      simp only [right,if_pos h,if_pos d,if_pos (Nat.succ_le_succ d),Nat.mul_one]
      omega
    by_cases e : X a=t
    · simp only [right,e,if_pos (Nat.le_refl _),if_neg (show ¬t+1≤t by omega),
        Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add]
      exact up_le _ _ _
    simp [right,show ¬t≤X a by omega,h]
  rw [total_add,total_add,total_mul,total_mul] at z
  rw [flux H U (right (t+1))] at z
  exact Nat.le_of_add_le_add_right z

theorem upper_mono (n M : Nat) (F : Pool) (f : Bits) (h : x≤y) :
    upper n M F f y≤upper n M F f x := by
  apply total_mono
  intro a _
  unfold right;split <;> split <;>omega

theorem steps_up (H : Uniform M n v F) (U : tally n f=u) (x : Nat)
    (base : u*v+n*d≤n*t) :
    u*v*upper n M F f (t+x)+x*(n*d*upper n M F f (t+x))≤u*v*upper n M F f t := by
  induction x with
  | zero => simp
  | succ x ih =>
    have p := step_up H U (t+x)
    have y : u*v+n*d≤n*(t+x+1) := Nat.le_trans base (Nat.mul_le_mul_left _ (by omega))
    have w := Nat.le_trans (Nat.mul_le_mul_right _ y) p
    rw [Nat.add_mul] at w
    have v := Nat.mul_le_mul_left x (Nat.mul_le_mul_left (n*d)
      (upper_mono n M F f (show t+x≤t+x+1 by omega)))
    rw [Nat.succ_mul,Nat.add_succ]
    change u*_ * upper _ _ _ _ (t+x+1) + (x*(_*upper _ _ _ _ (t+x+1))+
      _*upper _ _ _ _ (t+x+1))≤_ 
    omega

theorem twice_up (H : Uniform M n v F) (U : tally n f=u) (pos : 0<u*v)
    (base : u*v+n*d≤n*t) (secure : u*v≤n*(d*d)) :
    2*upper n M F f (t+d)≤upper n M F f t := by
  apply Nat.le_of_mul_le_mul_left _ pos
  have z := steps_up H U d base
  have h := Nat.mul_le_mul_right (upper n M F f (t+d)) secure
  rw [←Nat.mul_assoc n d d,Nat.mul_comm (n*d),Nat.mul_assoc d] at h
  rw [Nat.two_mul,Nat.mul_add]
  omega

theorem many_up (H : Uniform M n v F) (U : tally n f=u) (pos : 0<u*v)
    (base : u*v≤n*c) (secure : u*v≤n*(d*d)) (k : Nat) :
    2^k*upper n M F f (c+d*(k+1)) ≤ M := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    refine Nat.le_trans (total_mono _ (g:=fun _ => 1) ?_) (by rw [total_const,Nat.mul_one];omega)
    intro a _;dsimp only;unfold right;split <;> omega
  | succ k ih =>
    have w : u*v+n*d≤n*(c+d*(k+1)) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add base (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right d (by omega)))
    have e := twice_up H U pos w secure
    rw [Nat.pow_succ,Nat.mul_assoc,show c+d*(k.succ+1)=c+d*(k+1)+d by rw [Nat.mul_succ];omega]
    exact Nat.le_trans (Nat.mul_le_mul_left (2^k) e) ih

#print axioms many_up
end SampleFlux
