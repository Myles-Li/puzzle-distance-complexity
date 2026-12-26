-- SPDX-License-Identifier: MIT
import GridTransmit

/-!
对所有等概率二元矩阵取有限和，直接给出随机选表的失效率。
计算系数无需验证整张距离表。端到端实例用已证明成功的固定行列。
-/
namespace Grid.Dense.Sample
open PuzzleLogic SwitchCost Valley
variable {m n : Nat}

/-- 按顺序枚举每行的全部二元选择。 -/
def mass (m : Nat) : (n : Nat) → (Matrix m n → Nat) → Nat
  | 0,f => f Fin.elim0
  | n+1,f => mass m n (fun c => sum (fun a => f (extend a c)) (words m))

theorem constant (m n k : Nat) : mass m n (fun _ => k) = (2^m)^n*k := by
  induction n generalizing k with
  | zero => simp [mass]
  | succ n ih =>
    simp only [mass,sum_const,words_size,ih,Nat.pow_succ]
    ac_rfl

theorem scale (f : Matrix m n → Nat) (k : Nat) :
    mass m n (fun c => k*f c) = k*mass m n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mass,mass]
    simp only [sum_mul]
    exact ih _

theorem mono (f g : Matrix m n → Nat) (le : ∀ c, f c ≤ g c) : mass m n f ≤ mass m n g := by
  induction n with
  | zero => exact le _
  | succ n ih =>
    rw [mass,mass]
    exact ih _ _ (fun c => sum_bound _ (fun a => le (extend a c)))

theorem step (m n : Nat) :
    2*mass m (n+1) energy = 2^m*(3*mass m n energy) := by
  rw [←scale,mass]
  simp only [average_all,scale]

theorem expectation (m n : Nat) :
    2^n*mass m n energy ≤ (2^m)^n*(3^n*(2^m*2^m)) := by
  induction n with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,mass]
    simpa only [Nat.pow_zero,Nat.one_mul,greedy] using energy_bound m 0
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,step,Nat.pow_succ,Nat.pow_succ]
    calc
      _ = (2^m*3)*(2^n*mass m n energy) := by ac_rfl
      _ ≤ (2^m*3)*((2^m)^n*(3^n*(2^m*2^m))) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

#print axioms constant
#print axioms scale
#print axioms mono
#print axioms expectation

def danger (c : Matrix m (length m)) : Nat := if 2^(13*m) ≤ energy c then 1 else 0

theorem safe (c : Matrix m (length m)) (ok : danger c = 0) {x y : Bits m} (ne : x ≠ y) :
    6*m < distance (enc c x) (enc c y) := by
  apply spread c _ ne
  unfold danger at ok
  split at ok
  · contradiction
  exact Nat.lt_of_not_le (by assumption)

theorem ratio (m : Nat) :
    (2^31)^m * mass m (length m) danger ≤ (3^18*4)^m * (2^m)^(length m) := by
  have low := mono (fun c : Matrix m (length m) => 2^(13*m)*danger c) energy (by
    intro c
    simp only [danger]
    split
    · rw [Nat.mul_one];assumption
    simp)
  rw [scale] at low
  have cap := Nat.le_trans (Nat.mul_le_mul_left (2^(18*m)) low) (expectation m (18*m))
  rw [←Nat.mul_assoc,←Nat.pow_add,←Nat.add_mul,Nat.pow_mul,Nat.pow_mul 3,
    ←Nat.mul_pow,←Nat.mul_pow] at cap
  rw [Nat.mul_comm _ ((2^m)^(length m))]
  exact cap

theorem rare (m : Nat) :
    4^m * mass m (length m) danger ≤ 3^m * (2^m)^(length m) := by
  apply Nat.le_of_mul_le_mul_left _ (by exact Nat.pow_pos (by decide : 0<2^31) : 0<(2^31)^m)
  rw [Nat.mul_left_comm]
  have bd := Nat.mul_le_mul_left (4^m) (ratio m)
  apply Nat.le_trans bd
  rw [←Nat.mul_assoc,←Nat.mul_assoc,←Nat.mul_pow,←Nat.mul_pow]
  apply Nat.mul_le_mul_right
  cases m with
  | zero => exact Nat.le_refl _
  | succ => exact Nat.le_of_lt (strict_power (by decide) (Nat.succ_pos _))

#print axioms safe
#print axioms ratio
#print axioms rare

end Grid.Dense.Sample
