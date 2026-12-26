-- SPDX-License-Identifier: MIT
-- 两类均值的交叉乘积由类内乘积控制。清去分母后只需自然数乘法。
import AvgUniform
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {a b c d z r H : Nat} {X Y : Nat → Nat}

theorem pair_order (le : b≤a) (ha : z*a≤(z+1)*b) (hd : z*d≤(z+1)*c) :
    z^2*(a*d+b*c) ≤ (z^2+1)*(a*c+b*d) := by
  let x := a-b
  have ex : a=b+x := by dsimp only [x];omega
  have hx : z*x≤b := by rw [ex,Nat.mul_add,Nat.succ_mul] at ha;omega
  by_cases order : c≤d
  · let y := d-c
    have ey : d=c+y := by dsimp only [y];omega
    have hy : z*y≤c := by rw [ey,Nat.mul_add,Nat.succ_mul] at hd;omega
    have bound := Nat.mul_le_mul hx hy
    have spare := Nat.le_trans bound (Nat.mul_le_mul_right c le)
    have ev : a*d+b*c=a*c+b*d+x*y := by
      rw [ex,ey]
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    have lim : z^2*(x*y)≤a*c := by
      simpa only [Nat.pow_two,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using spare
    have nn := Nat.zero_le (b*d)
    rw [ev,Nat.mul_add _ _ (x*y),Nat.succ_mul]
    omega
  have h := Nat.mul_le_mul_left x (show d≤c by omega)
  have leq : a*d+b*c≤a*c+b*d := by
    rw [ex,Nat.add_mul,Nat.add_mul];omega
  exact Nat.mul_le_mul (Nat.le_succ _) leq

theorem pair (ha : z*a≤(z+1)*b) (hb : z*b≤(z+1)*a)
    (hc : z*c≤(z+1)*d) (hd : z*d≤(z+1)*c) :
    z^2*(a*d+b*c) ≤ (z^2+1)*(a*c+b*d) := by
  by_cases le : b≤a
  · exact pair_order le ha hd
  rw [Nat.add_comm (a*d),Nat.add_comm (a*c)]
  exact pair_order (by omega) hb hc

theorem sum_product (r : Nat) (X Y : Nat → Nat) :
    total r (fun i => total r (fun j => X i*Y j+X j*Y i)) =
    total r X*total r Y+total r X*total r Y := by
  simp only [total_add]
  rw [transpose r r (fun i j => X j*Y i)]
  have h : total r (fun i => total r (fun j => X i*Y j))=total r X*total r Y := by
    simp only [total_mul]
    rw [Nat.mul_comm (total r X),←total_mul]
    exact total_change _ (fun _ _ => Nat.mul_comm _ _)
  rw [h]

theorem pair_sum {D : Nat}
    (hx : ∀ i j, i<r → j<r → z*X i≤(z+1)*X j)
    (hy : ∀ i j, i<r → j<r → z*Y i≤(z+1)*Y j)
    (ok : ∀ i, i<r → D*(X i*Y i)≤H) :
    (D*z^2)*(total r X*total r Y) ≤ (z^2+1)*(r*(r*H)) := by
  have cross (i j : Nat) (hi : i<r) (hj : j<r) :
      (D*z^2)*(X i*Y j+X j*Y i)≤(z^2+1)*(H+H) := by
    rw [Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left D (pair (hx _ _ hi hj) (hx _ _ hj hi)
      (hy _ _ hi hj) (hy _ _ hj hi))) ?_
    rw [Nat.mul_left_comm D,Nat.mul_add D]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (ok i hi) (ok j hj))
  have whole :
      total r (fun i => total r (fun j => (D*z^2)*(X i*Y j+X j*Y i)))≤
      total r (fun _ => total r (fun _ => (z^2+1)*(H+H))) := by
    exact total_mono _ (fun i hi => total_mono _ (fun j hj => cross i j hi hj))
  simp only [total_mul] at whole
  simp only [sum_product,total_const] at whole
  rw [Nat.mul_add (D*z^2),Nat.mul_add r,Nat.mul_add r,Nat.mul_add (z^2+1)] at whole
  rw [←Nat.two_mul,←Nat.two_mul] at whole
  exact Nat.le_of_mul_le_mul_left whole (by decide)
end BoardSpread
#print axioms BoardSpread.pair_sum
