-- SPDX-License-Identifier: MIT
-- 对同一行同时控制全部 t+1 个系数。允许列表含重复元素，并且权重可在选行之后任意指定。
import Init
namespace Geo.Basin.Heat
set_option maxHeartbeats 1000000
universe u v
variable {α : Type u} {β : Type v}

def sum : List α → (α → Nat) → Nat
  | [], _ => 0
  | x::l, f => f x+sum l f

def terms (t : Nat) := List.range (t+1)

theorem term_info (n : Nat) (l : List Nat) :
    (List.range.loop n l).length=n+l.length ∧
    ∀ a, a∈List.range.loop n l ↔ a<n ∨ a∈l := by
  induction n generalizing l with
  | zero => simp [List.range.loop,Nat.not_lt_zero]
  | succ n ih =>
    obtain ⟨size,mem⟩ := ih (n::l)
    rw [List.range.loop,size,List.length_cons]
    refine ⟨by omega,?_⟩
    intro a
    rw [mem,List.mem_cons]
    by_cases h : a∈l
    · simp [h]
    simp only [h,or_false]
    omega

theorem term_mem {a t : Nat} : a∈terms t ↔ a≤t := by
  simp only [terms,List.range,(term_info _ _).2,List.not_mem_nil,or_false]
  omega

@[simp] theorem term_len (t : Nat) : (terms t).length=t+1 :=
  (term_info _ []).1

theorem sum_const (l : List α) (c : Nat) : sum l (fun _ => c)=l.length*c := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => rw [sum,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem sum_add (l : List α) (f g : α → Nat) :
    sum l (fun x => f x+g x)=sum l f+sum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [sum,ih,sum,sum]; omega

theorem sum_mul (l : List α) (f : α → Nat) (c : Nat) :
    sum l (fun x => f x*c)=sum l f*c := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => rw [sum,ih,sum,Nat.add_mul]

theorem mul_sum (l : List α) (c : Nat) (f : α → Nat) :
    c*sum l f=sum l (fun x => c*f x) := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => rw [sum,Nat.mul_add,ih,sum]

theorem sum_swap (l : List α) (k : List β) (f : α → β → Nat) :
    sum l (fun x => sum k (f x))=sum k (fun y => sum l (fun x => f x y)) := by
  induction l with
  | nil => simp [sum,sum_const]
  | cons a l ih =>
    rw [sum,ih]
    simp only [sum]
    rw [sum_add]

theorem sum_le {l : List α} {f g : α → Nat} (h : ∀ x∈l, f x≤g x) :
    sum l f≤sum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    exact Nat.add_le_add (h a (List.Mem.head _)) (ih (fun x m => h x (List.mem_cons_of_mem _ m)))

theorem sum_lt {l : List α} {f g : α → Nat} (h : ∀ x∈l, f x≤g x)
    (strict : ∃ x∈l, f x<g x) : sum l f<sum l g := by
  induction l with
  | nil => obtain ⟨_,m,_⟩ := strict; contradiction
  | cons a l ih =>
    have tail : ∀ x∈l, f x≤g x := fun x m => h x (List.mem_cons_of_mem _ m)
    obtain ⟨x,m,e⟩ := strict
    rw [sum,sum]
    rcases List.mem_cons.mp m with eq|mem
    · subst x
      exact Nat.add_lt_add_of_lt_of_le e (sum_le tail)
    exact Nat.add_lt_add_of_le_of_lt (h a (List.Mem.head _)) (ih tail ⟨x,mem,e⟩)

theorem member_of_nonempty {l : List α} (h : l≠[]) : ∃ x, x∈l := by
  cases l with
  | nil => contradiction
  | cons a l => exact ⟨a,List.Mem.head _⟩

theorem sum_above {l : List α} {x : α} (m : x∈l) (f : α → Nat) : f x≤sum l f := by
  induction m with
  | head => exact Nat.le_add_right _ _
  | tail _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

def red (l : List α) (K : Nat) (f : α → Nat) (x : α) :=
  if K*sum l f<l.length*f x then 1 else 0

theorem few (l : List α) (ne : l≠[]) (K : Nat) (f : α → Nat) :
    K*sum l (red l K f)<l.length := by
  by_cases bad : ∃ x∈l,K*sum l f<l.length*f x
  · obtain ⟨x,m,z⟩ := bad
    let g := fun y => K*sum l f*red l K f y
    let h := fun y => l.length*f y
    have paid : ∀ y∈l, g y≤h y := by
      intro y _
      dsimp only [g,h,red]
      split
      · rw [Nat.mul_one]; omega
      simp
    have strict : g x<h x := by
      dsimp only [g,h,red]
      rw [if_pos z,Nat.mul_one]
      exact z
    have bound := sum_lt paid ⟨x,m,strict⟩
    dsimp only [g,h] at bound
    rw [←mul_sum,←mul_sum,Nat.mul_right_comm] at bound
    exact Nat.lt_of_not_ge (fun e => Nat.not_le_of_gt bound (Nat.mul_le_mul_right _ e))
  have none : sum l (red l K f)≤sum l (fun _ => 0) := by
    apply sum_le
    intro x m
    rw [red,if_neg (fun z => bad ⟨x,m,z⟩)]
    exact Nat.le_refl _
  rw [sum_const,Nat.mul_zero] at none
  rw [Nat.eq_zero_of_le_zero none,Nat.mul_zero]
  cases l with
  | nil => contradiction
  | cons => exact Nat.succ_pos _


-- 坏列总计数严格小于行数，从而同一行可供所有温度共用。
theorem column_control (l : List α) (ne : l≠[]) (c : α → Nat → Nat) (t : Nat) :
    ∃ x∈l, ∀ a, a≤t → l.length*c x a≤(t+1)*sum l (fun y => c y a) := by
  let mark := fun x a => red l (t+1) (fun y => c y a) x
  let d := fun a => (t+1)*sum l (fun x => mark x a)
  have small (a : Nat) : d a<l.length := few l ne (t+1) (fun y => c y a)
  have strict : sum (terms t) d < sum (terms t) (fun _=>l.length) :=
    sum_lt (fun a _=>Nat.le_of_lt (small a)) ⟨0,term_mem.mpr (Nat.zero_le _),small 0⟩
  rw [sum_const,term_len] at strict
  change sum (terms t) (fun a => (t+1)*sum l (fun x=>mark x a)) < _ at strict
  rw [←mul_sum,←sum_swap l (terms t) mark] at strict
  apply Classical.byContradiction
  intro none
  have all (x : α) (m : x∈l) : 1≤sum (terms t) (mark x) := by
    by_cases bad : ∃ a, a≤t ∧ (t+1)*sum l (fun y => c y a)<l.length*c x a
    · obtain ⟨a,h,b⟩ := bad
      have z := sum_above (term_mem.mpr h) (mark x)
      change red l (t+1) (fun y=>c y a) x ≤ _ at z
      rw [red,if_pos b] at z
      exact z
    exact (none ⟨x,m,fun a h=>Nat.le_of_not_lt (fun err=>bad ⟨a,h,err⟩)⟩).elim
  have all2 := sum_le (f:=fun _=>1) (g:=fun x=>sum (terms t) (mark x)) all
  rw [sum_const,Nat.mul_one] at all2
  exact Nat.not_le_of_gt strict (Nat.mul_le_mul_left _ all2)

theorem average (l : List α) (ne : l≠[]) (c : α → Nat → Nat) (t : Nat) :
    ∃ x∈l, (∀ a, a≤t → l.length*c x a≤(t+1)*sum l (fun y => c y a)) ∧
      ∀ w : Nat → Nat, l.length*sum (terms t) (fun a => c x a*w a) ≤
        (t+1)*sum l (fun y => sum (terms t) (fun a => c y a*w a)) := by
  obtain ⟨x,h,bound⟩ := column_control l ne c t
  refine ⟨x,h,bound,?_⟩
  intro w
  rw [sum_swap l (terms t) (fun y a=>c y a*w a),
      mul_sum (terms t) l.length, mul_sum (terms t) (t+1)]
  apply sum_le
  intro a ha
  rw [sum_mul]
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (w a) (bound a (term_mem.mp ha))

end Geo.Basin.Heat
