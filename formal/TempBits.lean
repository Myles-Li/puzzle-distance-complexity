-- SPDX-License-Identifier: MIT

-- 每拍独立的接受硬币与一个固定的无限二进制串比较。
-- 前 k 位不能决定的硬币只有一个前缀。即使用任意规则补全这个前缀，
-- t 拍累计误差也至多 t / 2^k。
import TempPlenty
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Temp
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {n L t a b r : Nat} {V U : List (Normal n)} {x y : Normal n}

theorem Poly.mono {F : Nat → Nat → Nat} {c d : Nat} (p : Poly t F)
    (aa : a≤c) (bb : b≤d) : F a b ≤ F c d := by
  obtain ⟨f,g⟩ := p
  rw [g,g]
  exact sum_le (fun i _ => Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.pow_le_pow_left aa _) (Nat.pow_le_pow_left bb _)))

theorem Poly.stretch {F : Nat → Nat → Nat} (p : Poly t F)
    (a b d : Nat) : d^t*F a b=F (d*a) (d*b) := by
  obtain ⟨f,g⟩ := p
  rw [g,g,mul_sum]
  apply same_sum
  intro i m
  have e := term_mem.mp m
  rw [atom,atom,Nat.mul_pow,Nat.mul_pow]
  conv => lhs; arg 1; rw [←Nat.add_sub_of_le e,Nat.pow_add]
  ac_rfl

def fails (V : List (Normal n)) : Nat → Normal n → Nat → Nat → Nat
  | 0,x,_,_ => if x=rowGoal n then 0 else 1
  | t+1,x,a,b => if x=rowGoal n then 0 else
      sum V (fun y => Heat.jump V a b x y * fails V t y a b)

theorem wins_poly (V : List (Normal n)) (x : Normal n) (t : Nat) :
    Poly t (wins V t x) :=
  hit_poly V (Heat.jump V)
    (fun y z => ⟨Heat.coeff V y z true,Heat.coeff V y z false,fun _ _ => rfl⟩) _ t x

theorem fails_poly (V : List (Normal n)) (x : Normal n) (t : Nat) :
    Poly t (fails V t x) := by
  induction t generalizing x with
  | zero => exact Poly.constant _
  | succ t ih =>
    change Poly _ (fun a b => fails V (t+1) x a b)
    by_cases s : x=rowGoal n
    · simp only [fails,if_pos s]
      exact Poly.zero _
    simp only [fails,if_neg s]
    exact Poly.collect V (fun y a b => Heat.jump V a b x y * fails V t y a b)
      (fun y => (ih y).lift (Heat.coeff V x y true) (Heat.coeff V x y false))

theorem split_mass (h : FullSet V) (mx : x∈V) (t a b : Nat) :
    wins V t x a b + fails V t x a b=(4*(a+b))^t := by
  induction t generalizing x with
  | zero =>
    simp only [wins,hit,unit,fails,Nat.pow_zero]
    split <;> rfl
  | succ t ih =>
    simp only [wins,hit,fails]
    split
    · exact Nat.add_zero _
    rw [←sum_add]
    calc
      _ = sum V (fun y => Heat.jump V a b x y*(4*(a+b))^t) := by
        apply same_sum
        intro y m
        rw [←Nat.mul_add,←ih m]
        rfl
      _ = _ := by rw [sum_mul,row h a b x mx,Nat.pow_succ,Nat.mul_comm]

-- less 和 more 是严格小于、大于该固定串前 k 位的字符串数。
abbrev Stream := Nat → Bool

def less (p : Stream) : Nat → Nat
  | 0 => 0
  | k+1 => 2*less p k + if p k then 1 else 0

def more (p : Stream) : Nat → Nat
  | 0 => 0
  | k+1 => 2*more p k + if p k then 0 else 1

theorem prefixes (p : Stream) (k : Nat) : less p k+more p k+1=2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [less,more,Nat.pow_succ]
    split <;> omega

theorem refine_bits {F : Nat → Nat → Nat} (p : Stream) (k : Nat)
    (f : Poly t F) :
    2^t*F (less p k) (more p k)≤F (less p (k+1)) (more p (k+1)) := by
  rw [f.stretch,less,more]
  exact f.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)

#print axioms split_mass
#print axioms refine_bits

end
end Geo.Basin.Temp

