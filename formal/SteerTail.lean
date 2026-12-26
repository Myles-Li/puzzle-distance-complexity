-- SPDX-License-Identifier: MIT
-- 从逐步指数矩推出修改次数的显式尾界。只需要初始平均失败项之和至多四分之三。
import SteerMass
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n M z r t i j : Nat} {P : Nat → Board} {f : Board → Nat}

def ready (n : Nat) (f : Board → Nat) : Prop :=
  mass (n*n) ≤ 4*score n f (n*n) id

theorem ready_start (u : Roster (Regular n) M P)
    (bonus : 4*total M (fun i => f (P i))≤3*M) : ready n f := by
  have p : 0<M := by
    obtain ⟨j,hj,_⟩ := u.covers id (regular_id n); omega
  have a := Nat.mul_le_mul_left (mass (n*n)) bonus
  rw [Nat.mul_left_comm _ 4,←mix_exact u (regular_id n),Nat.mul_left_comm 4,
    Nat.mul_left_comm _ 3, Nat.mul_comm _ M, Nat.mul_left_comm 3] at a
  have b := Nat.le_of_mul_le_mul_left a p
  unfold ready score
  omega

theorem ready.pos (q : ready n f) : 0<score n f (n*n) id := by
  have := mass_pos (n*n);unfold ready at q;omega

theorem expected (u : Roster (Regular n) M P) (q : ready n f) (hz : 0<z) :
    z^(n*n)*total M (fun i => cost z (n*n) (output n z f (P i)).1)≤
      4*M*(z^2+1)^(n*n) := by
  let m := n*n
  have a := moment (regular_id n) (Nat.le_refl _) hz q.pos
  have d := Nat.mul_le_mul_right (z^m*expense n z f m id id) q
  rw [Nat.mul_assoc 4] at d
  have e := Nat.le_trans d (Nat.mul_le_mul_left 4 a)
  rw [money,Nat.mul_left_comm _ (mass m),Nat.mul_left_comm 4] at e
  have j := Nat.le_of_mul_le_mul_left e (mass_pos m)
  have g := Nat.mul_le_mul_left M j
  unfold expense at g
  rw [Nat.mul_left_comm M, mix_exact u (regular_id n)] at g
  refine remove_right (c:=mass m) ?_ (mass_pos m)
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans g (Nat.le_of_eq ?_))
  · dsimp only [m,bill,output];ac_rfl
  · try dsimp only [m]
    ac_rfl

theorem inflation (hz : 0<z) (w : z*t≤i) (h : i≤r) :
    2^t*z^r ≤ cost z r i := by
  have a := Nat.mul_le_mul_right (z^(i-z*t)) (scales_low hz t)
  have e : 2^t*z^i≤(z+1)^i := by
    rw [Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le w] at a
    refine Nat.le_trans a ?_
    have a' := Nat.mul_le_mul_left ((z+1)^(z*t)) (Nat.pow_le_pow_left (Nat.le_succ z) (i-z*t))
    rw [←Nat.pow_add,Nat.add_sub_of_le w] at a'
    exact a'
  have c := Nat.mul_le_mul_right (z^(r-i)) e
  rw [Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le h] at c
  exact c

def unlikely (n z r : Nat) (f : Board → Nat) (X : Board) :=
  if z*(3*r) ≤ (output n z f X).1 then 1 else 0

theorem global (u : Roster (Regular n) M P) (q : ready n f) (hz : 0<z)
    (room : n*n≤r*z^2) :
    2^r*total M (fun i => unlikely n z r f (P i))≤4*M := by
  have low (X : Board) :
      2^(3*r)*z^(n*n)*unlikely n z r f X ≤ cost z (n*n) (output n z f X).1 := by
    rw [unlikely];split
    · rename_i w
      rw [Nat.mul_one]
      exact inflation hz w (cap _ _ _ _ _ _ _)
    rw [Nat.mul_zero];exact Nat.zero_le _
  have e := total_mono M (fun i _ => low (P i))
  rw [total_mul] at e
  have v := Nat.le_trans (Nat.mul_le_mul_left (z^(n*n)) e) (expected u q hz)
  have s := scales (Nat.pow_pos hz) room
  have a := Nat.le_trans v (Nat.mul_le_mul_left (4*M) s)
  refine remove_right (c:=2^(2*r)*(z^2)^(n*n)) ?_
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.pow_pos hz)))
  refine Nat.le_trans (Nat.le_of_eq ?_) a
  rw [show 3*r=r+2*r by omega,Nat.pow_add 2 r (2*r),Nat.pow_two z,Nat.mul_pow]
  ac_rfl

theorem scarce (hn : 5≤n) (u : Roster (Regular n) M P) (q : ready n f) (hz : 0<z)
    (room : n*n≤r*z^2) :
    2^r*weighted n M P (unlikely n z r f)≤8*readers n M P := by
  have h : weighted n M P (unlikely n z r f)≤total M (fun i => unlikely n z r f (P i)) := by
    apply total_mono
    intro i _
    simp only [accept]
    split <;> simp
  have a := Nat.le_trans (Nat.mul_le_mul_left _ h) (global u q hz room)
  have b : 2*readers n M P=M := half_all hn u
  omega

#print axioms ready_start
#print axioms expected
#print axioms global
#print axioms scarce
end BoardSpread.Steer

