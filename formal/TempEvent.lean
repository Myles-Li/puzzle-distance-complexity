-- SPDX-License-Identifier: MIT
-- 把定时分布的界推广为“至多 t 步”界。第一次命中只计一次。
import TempVisit
open OptimalSearch
namespace Geo.Basin.Temp
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {α : Type} {x y z : α} {U V : List α} {g f : α → Nat}

variable {r c b t : Nat} {T : Matrix α} {goal : α}

theorem aggregate (t r c b : Nat) (u : Nat → Nat)
    (each : ∀ i, u i*c ≤ r^i*b) :
    sum (terms t) (fun i => u i*r^(t-i))*c≤(t+1)*r^t*b := by
  rw [←sum_mul, Nat.mul_assoc (t+1), ←term_len t, ←sum_const]
  apply sum_le
  intro i m
  have e := term_mem.mp m
  calc
    u i*r^(t-i)*c=u i*c*r^(t-i) := by ac_rfl
    _ ≤ r^i*b*r^(t-i) := Nat.mul_le_mul_right _ (each i)
    _ = _ := by rw [Nat.mul_right_comm,←Nat.pow_add,Nat.add_sub_of_le e]

theorem visit_bound (U : List α) (t : Nat)
    (each : ∀ i, sum U (atTime V T i x)*c ≤ r^i) :
    visits V T r U t x*c≤(t+1)*r^t := by
  simpa only [Nat.mul_one,visits] using
    aggregate t r c 1 (fun i => sum U (atTime V T i x))
      (fun i => by rw [Nat.mul_one]; exact each i)

theorem goal_bound (row : Row V T r) (goal : α) (t : Nat)
    (inc : ∀ x∈U, x∈V) (each : ∀ i, sum U (fun x => atTime V T i x goal)*c≤r^i*b) :
    sum U (hit V T r goal t)*c ≤ (t+1)*r^t*b := by
  calc
    _ ≤ sum U (fun x => visits V T r [goal] t x)*c :=
      Nat.mul_le_mul_right _ (sum_le (fun x m => goal_visits row goal t (inc x m)))
    _ = sum (terms t) (fun i => sum U (fun x => atTime V T i x goal) * r^(t-i))*c := by
      unfold visits
      rw [sum_swap]
      simp only [sum_mul,sum,Nat.add_zero]
    _ ≤ _ := aggregate t r c b _ each

theorem hit_poly (V : List α) (T : Nat → Nat → Matrix α)
    (linear : ∀ x y, ∃ u v, ∀ a b, T a b x y=u*a+v*b) (g : α) (t : Nat) (x : α) :
    Poly t (fun a b => hit V (T a b) (4*(a+b)) g t x) := by
  induction t generalizing x with
  | zero => exact Poly.constant _
  | succ t ih =>
    by_cases s : x=g
    · simp only [hit,if_pos s]
      exact Poly.mass _
    simp only [hit,if_neg s]
    refine Poly.collect V (fun z a b => T a b x z * hit V (T a b) (4*(a+b)) g t z) ?_
    intro z
    obtain ⟨u,v,m⟩ := linear x z
    simp only [m]
    exact (ih z).lift _ _

#print axioms goal_bound
#print axioms hit_poly

end
end Geo.Basin.Temp

