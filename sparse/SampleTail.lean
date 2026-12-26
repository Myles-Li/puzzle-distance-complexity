-- 超几何双侧尾界。把上下阈值每次向均值推进一格，直接比较两侧的置换流量。
import sparse.SampleSpread
namespace SampleFlux
open SharedLine (total total_mono total_add total_mul total_const total_change)
variable {n M u v i j x t : Nat} {f : Bits} {F : Pool}

def left (t x : Nat) := if x≤t then 1 else 0
def right (t x : Nat) := if t≤x then 1 else 0
def lower (n M : Nat) (F : Pool) (f : Bits) (t : Nat) :=
  total M (fun a => left t (found n F f a))
def upper (n M : Nat) (F : Pool) (f : Bits) (t : Nat) :=
  total M (fun a => right t (found n F f a))

theorem down_le (n u v x : Nat) : down n u v x ≤ n*x := by
  unfold down
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right x (by omega)

theorem up_le (u v x : Nat) : up u v x ≤ u*v :=
  Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem small (H : Uniform M n v F) (U : tally n f=u) (p : 0<u*v)
    (limit : 3*(n*(t+1))≤u*v) :
    2*lower n M F f t ≤ lower n M F f (t+1) := by
  let X := found n F f
  let c := u*v
  have a : total M (fun a => c*(2*left t (X a))) ≤
      total M (fun a => 3*(up u v (X a)*left (t+1) (X a+1))) := by
    apply total_mono
    intro a ha
    by_cases h : X a ≤ t
    · have q := Nat.mul_le_mul_left n (show X a≤t+1 by omega)
      have z : down n u v (X a)+c=up u v (X a)+n*(X a) := identity H U _ ha

      simp only [left,if_pos h,if_pos (Nat.succ_le_succ h),Nat.mul_one]
      change 3*(n*(t+1))≤c at limit
      omega
    simp [left,h]
  have b : total M (fun a => 3*(down n u v (X a)*left (t+1) (X a))) ≤
      total M (fun a => c * left (t+1) (X a)) := by
    apply total_mono
    intro a _
    by_cases h : X a≤t+1
    · have q := Nat.mul_le_mul_left n h
      have z := down_le n u v (X a)
      simp only [left,if_pos h,Nat.mul_one]
      change 3*(n*(t+1))≤c at limit
      omega
    simp [left,h]
  rw [total_mul,total_mul,total_mul] at a
  rw [total_mul,total_mul] at b
  rw [←flux H U (left (t+1))] at a
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans a b) p

theorem large (H : Uniform M n v F) (U : tally n f=u) (p : 0<u*v)
    (limit : 4*(u*v)≤3*(n*(t+1))) :
    4*upper n M F f (t+1) ≤ 3*upper n M F f t := by
  let X := found n F f
  let c := u*v
  have z : total M (fun a => c * (4*right (t+1) (X a)) +
          3*(up u v (X a)*right (t+1) (X a+1))) ≤
      total M (fun a => c * (3*right t (X a)) +
          3*(down n u v (X a)*right (t+1) (X a))) := by
    apply total_mono
    intro a ha
    by_cases h : t+1≤X a
    · have q := Nat.mul_le_mul_left n h
      have g : down n u v (X a)+c=up u v (X a)+n*(X a) := identity H U _ ha
      have d := show t≤X a by omega
      simp only [right,if_pos h,if_pos d,if_pos (Nat.succ_le_succ d),Nat.mul_one]
      change 4*c≤3*(n*(t+1)) at limit
      omega
    by_cases e : X a=t
    · simp only [right,e,if_pos (Nat.le_refl _),if_neg (show ¬t+1≤t by omega),
        Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add]
      have u0 : up u v t≤c := up_le _ _ _
      omega
    simp [right,show ¬t≤X a by omega,h]
  rw [total_add,total_add,total_mul,total_mul,total_mul,total_mul,total_mul,total_mul] at z
  rw [flux H U (right (t+1))] at z
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right z) p
end SampleFlux

namespace SampleFlux
open SharedLine (total total_mono total_add total_mul total_const total_change)
variable {n M u v i j x t : Nat} {f : Bits} {F : Pool}

theorem twice (H : Uniform M n v F) (U : tally n f=u) (p : 0<u*v)
    (limit : 4*(u*v)≤3*(n*(t+1))) :
    2*upper n M F f (t+3) ≤ upper n M F f t := by
  have a := large H U p limit
  have b := large H U p (t:=t+1) (by rw [Nat.mul_succ n (t+1)];omega)
  have c := large H U p (t:=t+2) (by rw [Nat.mul_succ n (t+2),Nat.mul_succ n (t+1)];omega)
  rw [show t+1+1=t+2 by omega] at b
  rw [show t+2+1=t+3 by omega] at c
  omega

theorem excludes_short (H : Uniform M n v F) (U : tally n f=u) (p : 0<u*v)
    (t k : Nat) (limit : 3*(n*(t+k))≤u*v) :
    2^k*lower n M F f t ≤ M := by
  induction k generalizing t with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    refine Nat.le_trans (total_mono _ (g:=fun _ => 1) ?_) (by rw [total_const,Nat.mul_one];omega)
    intro a _;dsimp only;unfold left;split <;> omega
  | succ k ih =>
    have step := small H U p (t:=t) (Nat.le_trans
      (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left n (by omega))) limit)
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left (2^k) step)
      (ih (t+1) (by rw [show t+1+k=t+(k+1) by omega];exact limit))

theorem excludes_excess (H : Uniform M n v F) (U : tally n f=u) (p : 0<u*v)
    (t k : Nat) (limit : 4*(u*v)≤3*(n*(t+1))) :
    2^k*upper n M F f (t+3*k) ≤ M := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    refine Nat.le_trans (total_mono _ (g:=fun _ => 1) ?_) (by rw [total_const,Nat.mul_one];omega)
    intro a _;dsimp only;unfold right;split <;> omega
  | succ k ih =>
    have step := twice H U p (t:=t+3*k)
      (Nat.le_trans limit (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left n (by omega))))
    rw [Nat.pow_succ,Nat.mul_assoc,show t+3*(k+1)=t+3*k+3 by omega]
    exact Nat.le_trans (Nat.mul_le_mul_left (2^k) step) ih

#print axioms excludes_short
#print axioms excludes_excess
end SampleFlux
