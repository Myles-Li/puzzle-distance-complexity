-- SPDX-License-Identifier: MIT
-- 模素数消去一、二和非零差。用 gcd 的乘法公式直接证明。
import PrimeInterval
set_option maxHeartbeats 1100000
namespace SmallPrime
variable {a b c d p i j k : Nat}

theorem Prime.cancel (h : Prime p) (pos : 0<a) (lt : a<p) (q : p∣a*b) : p∣b := by
  have e : p.gcd a=1 := by
    obtain ⟨k,g⟩ := Nat.gcd_dvd_left p a
    rcases h.2 _ _ g with x|x
    · exact x
    rw [x,Nat.mul_one] at g
    have := Nat.le_of_dvd pos (Nat.gcd_dvd_right p a)
    omega
  have u := Nat.dvd_gcd (Nat.dvd_mul_right p b) q
  rwa [Nat.gcd_mul_right,e,Nat.one_mul] at u

theorem diff_dvd (h : a%p=b%p) (e : a+c=b) : p∣c := by
  have t := Nat.mod_add_div a p
  have u := Nat.mod_add_div b p
  refine ⟨b/p-a/p,?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

theorem recover (hp : Prime p) (odd : 2<p) (inc : i<k) (bound : k<p)
    (lo : 0<d) (hi : d<p)
    (eq : ((i+d)*(i+d))%p+(k*k)%p=((k+d)*(k+d))%p+(i*i)%p) : False := by
  have close : ((i+d)*(i+d)+k*k)%p=((k+d)*(k+d)+i*i)%p := by
    rw [Nat.add_mod,Nat.add_mod ((k+d)*(k+d)),eq]
  have delta : (i+d)*(i+d)+k*k+2*(d*(k-i))=(k+d)*(k+d)+i*i := by
    rw [Nat.mul_sub_left_distrib]
    have := Nat.mul_le_mul_left d (Nat.le_of_lt inc)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm i d,Nat.mul_comm k d]
    omega
  have factor := hp.cancel lo hi (hp.cancel (by decide : 0<2) odd (diff_dvd close delta))
  have := Nat.le_of_dvd (show 0<k-i by omega) factor
  omega
end SmallPrime
#print axioms SmallPrime.recover
