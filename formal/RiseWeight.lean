-- SPDX-License-Identifier: MIT

-- 时间反演的一步上界。用幂的不等式表达加权密度，零质量也可直接参与。
import RiseFlow
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp.Rise
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r i j d B I : Nat} {V U : List (Normal n)} {x y : Normal n}

variable {E c v q a' : Nat}
def Cap (E B a q i : Nat) (F : Normal n → Nat) (V : List (Normal n)) :=
  ∀ y∈V, F y * B^(score n y) * q^E ≤ (4*B)^i * a^(score n y) * B^E

theorem right_cut {x y z : Nat} (h : x*z≤y*z) (p : 0<z) : x≤y := by
  rw [Nat.mul_comm x,Nat.mul_comm y] at h
  exact Nat.le_of_mul_le_mul_left h p

theorem raise_floor (pos : 0<a) (rise : a≤a') (above : E≤d)
    (h : v*B^d*a^E ≤ c*a^d*B^E) :
    v*B^d*a'^E≤c*a'^d*B^E := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le above
  have cut : v*B^(E+k)≤c*a^k*B^E := by
    apply right_cut _ (show 0<a^E from Nat.pow_pos pos)
    calc
      _ ≤ c*a^(E+k)*B^E := h
      _ = _ := by rw [Nat.pow_add]; ac_rfl
  calc
    _ ≤ c*a^k*B^E*a'^E := Nat.mul_le_mul_right _ cut
    _ ≤ c*a'^k*B^E*a'^E :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rise _)))
    _ = _ := by rw [Nat.pow_add]; ac_rfl

theorem convert {h f g : Nat} (pos : 0<a) (den : 0<B)
    (bound : v * B^d * q^E ≤ c * a^d * B^E)
    (balance : a^d*B^h*f=a^h*B^d*g) :
    v*f * B^h * q^E ≤ c*a^h*B^E*g := by
  apply right_cut _
    (show 0<B^d*a^d from Nat.mul_pos (Nat.pow_pos den) (Nat.pow_pos pos))
  calc
    _ = (v*B^d*q^E)*(a^d*B^h*f) := by ac_rfl
    _ ≤ (c*a^d*B^E)*(a^d*B^h*f) := Nat.mul_le_mul_right _ bound
    _ = _ := by rw [balance]; ac_rfl

theorem relax {F : Normal n → Nat} (cap : Cap E B a q i F V) (rise : a≤a') :
    Cap E B a' q i F V := by
  intro y m
  exact Nat.le_trans (cap y m) (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rise _)))

theorem update {F : Normal n → Nat} (cap : Cap E B a a i F V) (rise : a≤a')
    (pos : 0<a) (above : ∀ y∈V, 0<F y → E≤score n y) :
    Cap E B a' a' i F V := by
  intro y m
  rcases Nat.eq_zero_or_pos (F y) with zero|p
  · simp [zero]
  exact raise_floor pos rise (above y m p) (cap y m)

theorem advance {F F' : Normal n → Nat} (full : FullSet V)
    (pos : 0<a) (valid : a≤B)
    (cap : Cap E B a q i F V)
    (step : ∀ y∈V, F' y≤sum V (fun z => F z*Heat.jump V a (B-a) z y)) :
    Cap E B a q (i+1) F' V := by
  intro y m
  have mass := row full a (B-a) y m
  rw [Nat.add_sub_of_le valid] at mass
  calc
    _ ≤ sum V (fun z => F z*Heat.jump V a (B-a) z y) * B^(score n y)*q^E :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (step y m))
    _ ≤ sum V (fun z => ((4*B)^i*a^(score n y)*B^E)*Heat.jump V a (B-a) y z) := by
      rw [←sum_mul,←sum_mul]
      apply sum_le
      intro z mz
      have h := Heat.balance full a (B-a) mz m
      rw [Nat.add_sub_of_le valid] at h
      exact convert pos (by omega) (cap z mz) h
    _ = _ := by rw [←mul_sum,mass,Nat.pow_succ]; ac_rfl

#print axioms advance
#print axioms update

end
end Geo.Basin.Temp.Rise

