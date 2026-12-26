-- SPDX-License-Identifier: MIT
-- 有限状态空间上的自然数权重。所有对状态求和均只计一次。
import TempBernstein
import Budget
open OptimalSearch
namespace Geo.Basin.Temp
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {α : Type} {x y z : α} {U V : List α} {g f : α → Nat}

def unit (x y : α) : Nat := if x=y then 1 else 0

theorem u_self (x : α) : unit x x=1 := if_pos rfl

theorem u_zero (p : x≠y) : unit x y=0 := if_neg p

theorem one_hit (d : Distinct V) (m : x∈V) :
    sum V (fun y => unit x y*f y)=f x := by
  induction V with
  | nil => contradiction
  | cons y l ih =>
    rw [Distinct] at d
    rw [sum]
    rcases List.mem_cons.mp m with rfl|t
    · have h : sum l (fun z => unit x z*f z)=0 := blank_sum (fun z a => by
        rw [u_zero (show x≠z from fun e => d.1 (e.symm ▸ a)),Nat.zero_mul])
      rw [h,u_self,Nat.one_mul,Nat.add_zero]
    have ne : x≠y := fun e => d.1 (e ▸ t)
    rw [u_zero ne,Nat.zero_mul,Nat.zero_add,ih d.2 t]

theorem single (d : Distinct V) (m : x∈V) : sum V (unit x)=1 := by
  simpa using one_hit (f:=fun _ => 1) d m

theorem u_symm (x y : α) : unit x y=unit y x := by
  unfold unit
  by_cases e : x=y
  · subst y; rfl
  simp [e,Ne.symm e]

theorem sub (r : Distinct U) (s : Distinct V) (inc : ∀ x∈U, x∈V) (f : α → Nat) :
    sum U f ≤ sum V f := by
  calc
    sum U f=sum U (fun x => sum V (fun y => unit x y*f y)) :=
      same_sum (fun x m => (one_hit s (inc x m)).symm)
    _ = sum V (fun y => sum U (fun x => unit x y*f y)) := sum_swap _ _ _
    _ ≤ sum V f := by
      apply sum_le
      intro y _
      by_cases mem : y∈U
      · have e : sum U (fun x => unit x y*f y)=f y := by
          simp only [sum_mul]
          rw [show (fun x => unit x y)=unit y from funext fun _ => u_symm _ _,single r mem,Nat.one_mul]
        exact Nat.le_of_eq e
      have e : sum U (fun x => unit x y*f y)=0 := by
        apply blank_sum
        intro x m
        rw [u_zero (show x≠y from fun e => mem (e ▸ m)),Nat.zero_mul]
      rw [e]
      exact Nat.zero_le _

theorem precise (l : List α) (p : α → Prop) :
    Distinct l → Distinct (l.filter (fun x => decide (p x))) := by
  induction l with
  | nil => exact fun _ => True.intro
  | cons x l ih =>
    intro d
    rw [Distinct] at d
    rw [List.filter_cons]
    split
    · exact ⟨fun m => d.1 (List.mem_filter.mp m).1,ih d.2⟩
    exact ih d.2

theorem member {p : α → Prop} :
    x∈V.filter (fun y => decide (p y)) ↔ x∈V ∧ p x := by
  rw [List.mem_filter,decide_eq_true_eq]

theorem ones (U : List α) (x : α) :
    (1≤sum U (unit x)) ↔ x∈U := by
  constructor
  · intro h
    apply Classical.byContradiction; intro m
    have e : sum U (unit x)=0 := blank_sum (fun y n => u_zero (fun eq => m (eq.symm ▸ n)))
    omega
  intro m
  exact Nat.le_trans (Nat.le_of_eq (u_self x).symm) (sum_above m _)

end
end Geo.Basin.Temp

