-- SPDX-License-Identifier: MIT
-- 单拍质量是四倍分母。a 表示接受份额，b 表示拒绝份额。
import TempEvent
import HeatKernel
import HeatRates
import HeatPay
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r : Nat} {V U : List (Normal n)} {x y : Normal n}

def wins (V : List (Normal n)) (t : Nat) (x : Normal n) (a b : Nat) :=
  hit V (Heat.jump V a b) (4*(a+b)) (rowGoal n) t x

theorem independent (V U : List (Normal n)) (ne : U≠[]) (t : Nat) :
    ∃ x∈U, ∀ a b, U.length*wins V t x a b ≤
        (t+1)*sum U (fun y => wins V t y a b) := by
  refine Poly.uniform U ne (wins V t) (fun x => ?_)
  exact hit_poly V (Heat.jump V)
    (fun y z => ⟨Heat.coeff V y z true,Heat.coeff V y z false,fun _ _ => rfl⟩) _ t x

theorem row (h : FullSet V) (a b : Nat) : Row V (Heat.jump V a b) (4*(a+b)) :=
  fun _ m => stochastic h a b m

theorem detailed (h : FullSet V) (pa : 0<a) (b : Nat) (t : Nat) (mx : x∈V) (my : y∈V) :
    a^(score n x)*(a+b)^(score n y)*atTime V (Heat.jump V a b) t x y =
    a^(score n y)*(a+b)^(score n x)*atTime V (Heat.jump V a b) t y x :=
  reverse_time (p:=fun z => a^(score n z)) (q:=fun z => (a+b)^(score n z))
    h.1 (fun _ u _ v => Heat.balance h a b u v) (fun _ => Nat.pow_pos pa)
    (fun _ => Nat.pow_pos (show 0<a+b by omega)) t x mx y my

-- 更高分时，不必在所有合法盘之间逐一估计转移概率。
theorem uphill (h : FullSet V) (den : 0<a+b) (t : Nat) (mx : x∈V) (my : y∈V)
    {k : Nat} (up : score n y=score n x+k) :
    atTime V (Heat.jump V a b) t x y*(a+b)^k ≤ (4*(a+b))^t * a^k := by
  rcases Nat.eq_zero_or_pos a with zero|pa
  · subst a
    by_cases flat : k=0
    · simpa [flat] using mass_le h.1 (row h 0 b) t mx my
    rcases Nat.eq_zero_or_pos (atTime V (Heat.jump V 0 b) t x y) with e|p
    · rw [e,Nat.zero_mul]; exact Nat.zero_le _
    have low := frozen_time (e:=score n) (fun _ m _ n => frozen h m n) t mx my p
    omega
  have e := detailed h pa b t mx my
  rw [up,Nat.pow_add,Nat.pow_add] at e
  have kpos : 0<a^(score n x)*(a+b)^(score n x) :=
    Nat.mul_pos (Nat.pow_pos pa) (Nat.pow_pos den)
  have same : atTime V (Heat.jump V a b) t x y*(a+b)^k=
      atTime V (Heat.jump V a b) t y x*a^k := by
    apply Nat.eq_of_mul_eq_mul_left kpos
    calc
      _ = a^(score n x)*((a+b)^(score n x)*(a+b)^k)*atTime V (Heat.jump V a b) t x y := by ac_rfl
      _ = _ := e
      _ = _ := by ac_rfl
  rw [same]
  exact Nat.mul_le_mul_right _ (mass_le h.1 (row h a b) t my mx)

theorem to_goal (h : FullSet V) (pa : 0<a) (b : Nat) (t : Nat) (mx : x∈V)
    (mg : rowGoal n∈V) (s : score n x=r) :
    atTime V (Heat.jump V a b) t x (rowGoal n) * a^r =
      atTime V (Heat.jump V a b) t (rowGoal n) x * (a+b)^r := by
  have q := detailed h pa b t mx mg
  rw [goal_score,s,Nat.pow_zero,Nat.pow_zero,Nat.mul_one,Nat.one_mul] at q
  rw [Nat.mul_comm, q, Nat.mul_comm]

#print axioms independent
#print axioms uphill
#print axioms to_goal

end
end Geo.Basin.Temp

