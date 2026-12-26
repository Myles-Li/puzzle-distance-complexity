-- SPDX-License-Identifier: MIT
-- 每拍都掷一次硬币。把到达质量按正面次数分成 t+1 项，
-- 所有系数均为非负整数，选定初盘时不需要提前知道温度。
import HeatAverage
namespace Geo.Basin.Temp
open Heat
set_option maxHeartbeats 1200000

variable {α : Type} {l : List α} {f g : α → Nat}

theorem same_sum (e : ∀ x∈l, f x=g x) : sum l f=sum l g :=
  Nat.le_antisymm (sum_le (fun x m => Nat.le_of_eq (e x m)))
    (sum_le (fun x m => Nat.le_of_eq (e x m).symm))

theorem blank_sum (e : ∀ x∈l, f x=0) : sum l f=0 := by
  rw [same_sum (g:=fun _ => 0) e,sum_const,Nat.mul_zero]

theorem range_acc (f : Nat → Nat) (t : Nat) (l : List Nat) :
    sum (List.range.loop t l) f=sum (List.range t) f+sum l f := by
  induction t generalizing l with
  | zero => simp [List.range,List.range.loop,sum]
  | succ t ih =>
    rw [List.range,List.range.loop,List.range.loop,ih,ih]
    simp [sum,Nat.add_assoc]

theorem range_shift (f : Nat → Nat) (t : Nat) (l : List Nat) :
    sum (List.range.loop (t+1) l) f=f 0+sum (List.range t) (fun j => f (j+1))+sum l f := by
  induction t generalizing l with
  | zero => simp [List.range,List.range.loop,sum]
  | succ t ih =>
    rw [List.range.loop,ih,show List.range (t+1)=List.range.loop t [t] from rfl,range_acc]
    simp [sum,Nat.add_assoc]


theorem head_sum (t : Nat) (f : Nat → Nat) :
    sum (terms (t+1)) f=f 0+sum (terms t) (fun j => f (j+1)) := by
  unfold terms
  rw [show List.range (t+1+1)=List.range.loop (t+1+1) [] from rfl,range_shift]
  simp [sum]

theorem tail_sum (t : Nat) (f : Nat → Nat) :
    sum (terms (t+1)) f=sum (terms t) f+f (t+1) := by
  change sum (List.range.loop (t+1) [t+1]) f=_
  rw [range_acc]
  simp [sum,terms]

def atom (t a b i : Nat) := a^i*b^(t-i)

def Poly (t : Nat) (F : Nat → Nat → Nat) :=
  ∃ c : Nat → Nat, ∀ a b, F a b=sum (terms t) (fun i => c i*atom t a b i)

namespace Poly
variable {F G : Nat → Nat → Nat} {t : Nat}

theorem constant (v : Nat) : Poly 0 (fun _ _ => v) := by
  refine ⟨fun _ => v,fun a b => ?_⟩
  change v=sum [0] _
  simp [atom,sum]

theorem zero (t : Nat) : Poly t (fun _ _ => 0) := by
  exact ⟨fun _ => 0,fun _ _ => (blank_sum (fun _ _ => Nat.zero_mul _)).symm⟩

theorem plus (u : Poly t F) (v : Poly t G) : Poly t (fun a b => F a b+G a b) := by
  obtain ⟨c,h⟩ := u
  obtain ⟨d,k⟩ := v
  exact ⟨fun i => c i+d i,fun a b => by simp only [h,k,Nat.add_mul,sum_add]⟩

theorem scale (u : Poly t F) (z : Nat) : Poly t (fun a b => z*F a b) := by
  obtain ⟨c,h⟩ := u
  exact ⟨fun i => z*c i,fun a b => by simp only [h,mul_sum,Nat.mul_assoc]⟩

theorem heads (u : Poly t F) : Poly (t+1) (fun a b => a*F a b) := by
  obtain ⟨c,h⟩ := u
  refine ⟨fun i => if i=0 then 0 else c (i-1),?_⟩
  intro a b
  dsimp only
  rw [h,mul_sum,head_sum]
  simp only [if_true,Nat.zero_mul,Nat.zero_add,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
  apply same_sum
  intro i _
  rw [atom,atom,Nat.pow_succ,Nat.succ_sub_succ_eq_sub]
  ac_rfl

theorem tails (u : Poly t F) : Poly (t+1) (fun a b => b*F a b) := by
  obtain ⟨c,h⟩ := u
  refine ⟨fun i => if i≤t then c i else 0,?_⟩
  intro a b
  dsimp only
  rw [h,mul_sum,tail_sum,if_neg (by omega),Nat.zero_mul,Nat.add_zero]
  apply same_sum
  intro i m
  have bound := term_mem.mp m
  rw [if_pos bound,atom,atom,show t+1-i=t-i+1 by omega,Nat.pow_succ b]
  ac_rfl

theorem lift (u : Poly t F) (x y : Nat) :
    Poly (t+1) (fun a b => (x*a+y*b)*F a b) := by
  simp only [Nat.add_mul,Nat.mul_assoc]
  exact (u.heads.scale x).plus (u.tails.scale y)

theorem collect (l : List α) (f : α → Nat → Nat → Nat) (p : ∀ x, Poly t (f x)) :
    Poly t (fun a b => sum l (fun x => f x a b)) := by
  induction l with
  | nil => exact zero _
  | cons x l ih => exact (p x).plus ih

theorem mass (t : Nat) : Poly t (fun a b => (4*(a+b))^t) := by
  induction t with
  | zero => exact constant 1
  | succ t ih =>
    have e : (fun a b : Nat => (4*(a+b))^(t+1)) =
        (fun a b : Nat => (4*a+4*b)*(4*(a+b))^t) := by
      funext a b
      rw [Nat.pow_succ,←Nat.mul_add,Nat.mul_comm]
    rw [e]
    exact ih.lift _ _

theorem uniform (l : List α) (ne : l≠[]) (f : α → Nat → Nat → Nat) (p : ∀ x, Poly t (f x)) :
    ∃ x∈l, ∀ a b, l.length*f x a b ≤ (t+1)*sum l (fun y => f y a b) := by
  let c := fun x => Classical.choose (p x)
  obtain ⟨x,m,_,u⟩ := average l ne c t
  refine ⟨x,m,?_⟩
  intro a b
  have eq (y : α) : f y a b=sum (terms t) (fun i => c y i*atom t a b i) :=
    Classical.choose_spec (p y) a b
  simp only [eq]
  exact u (atom t a b)

end Poly
#print axioms Poly.uniform
end Geo.Basin.Temp

