-- SPDX-License-Identifier: MIT
-- 命中事件只计一次。访问次数可重复，作为命中事件的上界。
import TempPower
open OptimalSearch
namespace Geo.Basin.Temp
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {α : Type} {x y z : α} {U V : List α} {g f : α → Nat}

def hit (V : List α) (T : Matrix α) (r : Nat) (g : α) : Nat → α → Nat
  | 0,x => unit x g
  | t+1,x => if x=g then r^(t+1)
              else sum V (fun z => T x z*hit V T r g t z)

def visits (V : List α) (T : Matrix α) (r : Nat) (U : List α) (t : Nat) (x : α) :=
  sum (terms t) (fun i => sum U (atTime V T i x) * r^(t-i))

variable {r : Nat} {T : Matrix α} {goal : α}

theorem hit_le (row : Row V T r) (goal : α) (t : Nat) (m : x∈V) :
    hit V T r goal t x ≤ r^t := by
  induction t generalizing x with
  | zero =>
    rw [hit,Nat.pow_zero,unit]
    split <;> omega
  | succ t ih =>
    rw [hit]
    split
    · exact Nat.le_refl _
    calc
      _ ≤ sum V (fun z => T x z*r^t) := sum_le (fun _ u => Nat.mul_le_mul_left _ (ih u))
      _ = _ := by rw [sum_mul,row x m,Nat.pow_succ,Nat.mul_comm]

theorem first_visit (V : List α) (T : Matrix α) (r t : Nat) (m : x∈U) :
    r^t ≤ visits V T r U t x := by
  have h := sum_above (term_mem.mpr (Nat.zero_le t))
    (fun i => sum U (atTime V T i x) * r^(t-i))
  apply Nat.le_trans _ h
  simpa [atTime] using Nat.mul_le_mul_right (r^t) ((ones U x).mpr m)

theorem flow (V U : List α) (T : Matrix α) (r i t : Nat) (x : α) :
    sum V (fun z => T x z*(sum U (atTime V T i z)*r^(t-i))) =
      sum U (atTime V T (i+1) x)*r^(t-i) := by
  simp only [←Nat.mul_assoc,sum_mul]
  congr 1
  simp only [mul_sum]
  rw [sum_swap]
  rfl

theorem later (V U : List α) (T : Matrix α) (r t : Nat) (x : α) :
    sum V (fun z => T x z*visits V T r U t z) ≤ visits V T r U (t+1) x := by
  unfold visits
  rw [head_sum]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  simp only [mul_sum,Nat.succ_sub_succ_eq_sub]
  rw [sum_swap]
  apply sum_le
  intro i _
  exact Nat.le_of_eq (flow V U T r i t x)

-- 从任意初始状态沿支持边，在首次访问 U 前保持 good。
-- 只要 good 蕴含目标不可能在 U 外，就可以按访问 U 的时刻作并集界。
theorem crossing (row : Row V T r) (U : List α) (good : α → Prop)
    (out : ∀ x∈V, good x → x∉U → x≠goal)
    (step : ∀ x∈V, good x → x∉U → ∀ y∈V, 0<T x y → good y)
    (t : Nat) (m : x∈V) (ok : good x) :
    hit V T r goal t x ≤ visits V T r U t x := by
  induction t generalizing x with
  | zero =>
    by_cases a : x∈U
    · exact Nat.le_trans (hit_le row _ _ m) (first_visit _ _ _ _ a)
    rw [hit,u_zero (out x m ok a)]
    exact Nat.zero_le _
  | succ t ih =>
    by_cases a : x∈U
    · exact Nat.le_trans (hit_le row _ _ m) (first_visit _ _ _ _ a)
    rw [hit,if_neg (out x m ok a)]
    apply Nat.le_trans _ (later _ _ _ _ _ _)
    apply sum_le
    intro z n
    rcases Nat.eq_zero_or_pos (T x z) with v|v
    · simp [v]
    exact Nat.mul_le_mul_left _ (ih n (step x m ok a z n v))

theorem goal_visits (row : Row V T r) (goal : α) (t : Nat) (m : x∈V) :
    hit V T r goal t x ≤ visits V T r [goal] t x :=
  crossing row _ (fun _ => True) (fun _ _ _ a e => a (List.mem_cons.mpr (Or.inl e)))
    (fun _ _ _ _ _ _ _ => trivial) t m trivial

#print axioms crossing

end
end Geo.Basin.Temp

