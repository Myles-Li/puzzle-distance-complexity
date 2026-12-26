/-
SPDX-License-Identifier: MIT
接入固定有理接受率的滑块命中事件。任何提前结束且不伪造成功的规则，
其成功质量都不超过把剩余方向和硬币全部补齐之后的完整命中质量。
-/
import HeatReset
import TempPlenty
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp.Reset
open Heat
set_option maxHeartbeats 1150000
noncomputable section
open Classical
variable {n r k a b p q u v c e j t : Nat} {x : Normal n} {V : List (Normal n)}

theorem extend {α : Type} (W : List α) (T : Matrix α) (g : α) (t k c : Nat) (y : α) :
    hit W T c g t y*c^k ≤ hit W T c g (t+k) y := by
  induction t generalizing y with
  | zero =>
    rw [Nat.zero_add,hit,unit]
    by_cases h : y=g
    · rw [if_pos h,Nat.one_mul]
      cases k <;> simp [hit,unit,h]
    rw [if_neg h,Nat.zero_mul]
    exact Nat.zero_le _
  | succ t ih =>
    rw [Nat.succ_add,hit,hit]
    split
    · rw [←Nat.pow_add, Nat.succ_add]
      exact Nat.le_refl _
    rw [←sum_mul]
    exact sum_le (fun z _ => by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (ih z))

-- u/v 为本轮的条件成功率。任意选择固定 a/(a+b)，可在期限前主动放弃。
def Episode (V : List (Normal n)) (x : Normal n) (r u v : Nat) :=
  0<v ∧ ∃ a b : Nat, 0<a+b ∧
    u*(4*(a+b))^(ticks r)≤v*wins V (ticks r) x a b

theorem short (pos : 0<a+b) (early : t≤ticks r) (den : 0<v)
    (sub : u*(4*(a+b))^t≤v*wins V t x a b) : Episode V x r u v := by
  refine ⟨den,a,b,pos,?_⟩
  have pad : t+(ticks r-t)=ticks r := Nat.add_sub_of_le early
  have bound := extend V (Heat.jump V a b) (rowGoal n) t (ticks r-t) (4*(a+b)) x
  rw [pad] at bound
  calc
    _ = u*(4*(a+b))^t*(4*(a+b))^(ticks r-t) := by rw [Nat.mul_assoc,←Nat.pow_add,pad]
    _ ≤ v*wins V t x a b*(4*(a+b))^(ticks r-t) := Nat.mul_le_mul_right _ sub
    _ ≤ _ := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ bound

theorem fixed (V : List (Normal n)) (x : Normal n) (pos : 0<a+b) (early : t≤ticks r) :
    Episode V x r (wins V t x a b) ((4*(a+b))^t) :=
  short pos early (Nat.pow_pos (Nat.mul_pos (by decide) pos)) (Nat.le_of_eq (Nat.mul_comm _ _))

theorem transfer {d w : Nat} (pos : 0<d) (sub : u*d≤v*w) (low : w*c≤d*e) :
    u*c≤v*e := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = u*d*c := by ac_rfl
    _ ≤ v*w*c := Nat.mul_le_mul_right _ sub
    _ = v*(w*c) := Nat.mul_assoc _ _ _
    _ ≤ v*(d*e) := Nat.mul_le_mul_left _ low
    _ = _ := by ac_rfl

theorem one (h : FullSet V) (good : Slow x r) : Hazard (Episode V x r) (2^r) 1 := by
  intro u v trial
  obtain ⟨den,a,b,pos,sub⟩ := trial
  have low := good V h a b pos
  have le : u*2^r≤v*1 := transfer (Nat.pow_pos (Nat.mul_pos (by decide) pos)) sub
    (by rw [Nat.mul_one];exact low)
  have up : u≤u*2^r := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  exact ⟨den,by omega,le⟩

theorem rational (h : FullSet V) (good : Slow x r) (plan : Trials (Episode V x r) k p q) :
    0<q ∧ p≤q ∧ p*2^r≤q*k ∧ q*(2^r-1)^k≤(q-p)*(2^r)^k := by
  obtain ⟨den,prob,safe⟩ := union (one h good) plan
  exact ⟨den,prob,by simpa using safe,product (one h good) plan⟩

#print axioms short
#print axioms fixed
#print axioms rational
end
end Geo.Basin.Temp.Reset
