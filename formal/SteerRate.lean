-- SPDX-License-Identifier: MIT
-- 以剩余补全数为分母，比较照搬当前选择与改用最优选择的指数费用。
import AvgPowers
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {s t z m a b x y u R W D H : Nat}

-- w 是一个节点所有孩子的最好分数乘分支数，s 是父分数。
-- d=w-s，展开后只需 z*d*w ≤ w²+z*(z+1)*d²。
theorem slack (z D W : Nat) :
    z*D*W ≤ W*W+z*(z+1)*(D*D) := by
  rcases Nat.le_total (z*D) W with a|a
  · exact Nat.le_trans (Nat.mul_le_mul_right _ a) (Nat.le_add_right _ _)
  have q : z*D*W≤z*D*((z+1)*D) :=
    Nat.mul_le_mul_left _ (Nat.le_trans a (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  rw [Nat.mul_mul_mul_comm z D] at q
  exact Nat.le_trans q (Nat.le_add_left _ _)

theorem curve (h : s≤W) (z : Nat) :
    z*s*(z*W+(z+1)*(W-s)) ≤ (z^2+1)*(W*W) := by
  let D := W-s
  have e : s+D=W := Nat.add_sub_of_le h
  have calc1 : z*s*(z*W+(z+1)*D)+z*(z+1)*(D*D)=z^2*(W*W)+z*D*W := by
    conv =>
      rhs
      lhs
      rw [Nat.pow_two,←e]
    conv =>
      rhs
      rhs
      rw [←e]
    conv =>
      lhs
      lhs
      rhs
      lhs
      rw [←e]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    ac_rfl
  have t := slack z D W
  rw [Nat.add_mul (z^2), Nat.one_mul]
  change z*s*(z*W+(z+1)*D) ≤ _
  omega

def alter (z R x : Nat) : Prop := (z+1)*x<z*R
instance testAlter (z R x : Nat) : Decidable (alter z R x) :=
  inferInstanceAs (Decidable ((z+1)*x<z*R))

def pay (z R x : Nat) : Nat := if alter z R x then z+1 else z
def keep (z R x : Nat) : Nat := if alter z R x then R else x

theorem positive (hz : 0<z) (p : 0<R) (x : Nat) : 0<keep z R x := by
  unfold keep alter
  split
  · exact p
  by_cases h : x=0
  · subst x; have := Nat.mul_pos hz p; simp only [Nat.mul_zero] at *;omega
  omega

theorem tangent (h : x≤R) (z : Nat) :
    R*R*pay z R x ≤ (z*R+(z+1)*(R-x))*keep z R x := by
  have e := Nat.add_sub_of_le h
  unfold pay keep alter
  split
  · rename_i w
    rw [Nat.mul_right_comm R R, Nat.mul_comm R (z+1)]
    apply Nat.mul_le_mul_right
    have q := congrArg (fun t => (z+1)*t) e
    dsimp at q
    rw [Nat.mul_add] at q
    omega
  · rename_i w
    have q := Nat.mul_le_mul_right (R-x) (Nat.le_of_not_gt w)
    have a : R*R*z=z*R*x+z*R*(R-x) := by rw [←Nat.mul_add,e]; ac_rfl
    rw [a,Nat.add_mul]
    apply Nat.add_le_add_left
    rw [Nat.mul_right_comm (z+1)]
    exact q

theorem line (h : x≤R) (unit : keep z R x*y≤H) :
    R*R*(pay z R x*y)≤(z*R+(z+1)*(R-x))*H := by
  rw [←Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right y (tangent h z))
    (by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ unit)

theorem deficit (f : Nat → Nat) (h : ∀ i, i<m → f i≤R) :
    total m f + total m (fun i => R-f i) = m*R := by
  rw [←total_add,←total_const]
  exact total_change _ (fun i p => Nat.add_sub_of_le (h i p))

theorem average (f g : Nat → Nat) (hi : ∀ i, i<m → f i≤R)
    (enough : s≤total m f) (hs : 0<s) (unit : ∀ i, i<m → keep z R (f i)*g i≤H) :
    z*s*total m (fun i => pay z R (f i)*g i) ≤ (z^2+1)*(m*m)*H := by
  have eq := deficit f hi
  have p : 0<R := by
    by_cases q : R=0
    · rw [q,Nat.mul_zero] at eq;omega
    omega
  have t : R*R*total m (fun i => pay z R (f i)*g i) ≤
      H*(z*(m*R)+(z+1)*(m*R-s)) := by
    have top : ∀ i, i<m → R*R*(pay z R (f i)*g i) ≤ H*(z*R+(z+1)*(R-f i)) :=
      fun i h => Nat.le_trans (line (hi i h) (unit i h)) (Nat.le_of_eq (Nat.mul_comm _ _))
    have a := total_mono m top
    rw [total_mul,total_mul,total_add,total_const,total_mul,Nat.mul_left_comm m z] at a
    exact Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by omega)) _))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos p p)
  rw [Nat.mul_left_comm (R*R)]
  refine Nat.le_trans (Nat.mul_le_mul_left _ t) ?_
  rw [Nat.mul_left_comm (z*s)]
  refine Nat.le_trans (Nat.mul_le_mul_left H (curve (W:=m*R) (s:=s) (by omega) z)) ?_
  exact Nat.le_of_eq (by ac_rfl)

#print axioms tangent
#print axioms curve
#print axioms average
end BoardSpread.Steer

