-- SPDX-License-Identifier: MIT
-- 从第一个方向开始的递推与从最后一个方向开始的递推相同。
-- 每一步含 4B 个有标号的等可能结果。下面使用一般步质量 r。
import TempFinite
open OptimalSearch
namespace Geo.Basin.Temp
open Heat
set_option maxHeartbeats 1200000
noncomputable section
open Classical
variable {α : Type} {x y z : α} {U V : List α} {g f : α → Nat}

abbrev Matrix (α : Type) := α → α → Nat

def atTime (V : List α) (T : Matrix α) : Nat → Matrix α
  | 0 => unit
  | k+1 => fun x y => sum V (fun z => T x z*atTime V T k z y)

variable {t r : Nat} {T : Matrix α}
def Row (V : List α) (T : Matrix α) (r : Nat) := ∀ x∈V, sum V (T x)=r

theorem total_mass (d : Distinct V) (row : Row V T r) (t : Nat) (h : x∈V) :
    sum V (atTime V T t x)=r^t := by
  induction t generalizing x with
  | zero => rw [atTime,single d h,Nat.pow_zero]
  | succ t ih =>
    change sum V (fun y => sum V (fun z => T x z*atTime V T t z y))=_
    rw [sum_swap]
    calc
      _ = sum V (fun z => T x z*r^t) := by
        apply same_sum
        intro z m
        rw [←mul_sum,ih m]
      _ = _ := by rw [sum_mul,row _ h,Nat.pow_succ,Nat.mul_comm]

theorem ending (d : Distinct V) (T : Matrix α) (t : Nat) (h : x∈V) (k : y∈V) :
    atTime V T (t+1) x y=sum V (fun z => atTime V T t x z*T z y) := by
  induction t generalizing x with
  | zero =>
    rw [atTime,atTime,one_hit (f:=fun z => T z y) d h]
    have e : (fun z => T x z*unit z y)=(fun z => unit y z*T x z) :=
      funext fun z => by rw [u_symm z y,Nat.mul_comm]
    change sum V (fun z => T x z*unit z y)=T x y
    rw [e,one_hit (f:=T x) d k]
  | succ t ih =>
    rw [atTime]
    calc
      _ = sum V (fun z => sum V (fun w => T x z*atTime V T t z w*T w y)) := by
        apply same_sum
        intro z m
        rw [ih m,mul_sum]
        exact same_sum (fun w _ => (Nat.mul_assoc _ _ _).symm)
      _ = _ := by
        rw [sum_swap]
        apply same_sum
        intro w _
        rw [sum_mul,atTime]

theorem mass_le (d : Distinct V) (row : Row V T r) (t : Nat) (a : x∈V) (b : y∈V) :
    atTime V T t x y≤r^t :=
  Nat.le_trans (sum_above b _) (Nat.le_of_eq (total_mass d row t a))

-- 每对状态满足正反使用的质量相同。将两侧权因子分开，可免去实数和归一化常数。
def Balanced (V : List α) (T : Matrix α) (p q : α → Nat) :=
  ∀ x∈V, ∀ y∈V, p x*q y*T x y=p y*q x*T y x

theorem reverse_aux {a b c d e f i j k l : Nat}
    (u : a*d*i=c*b*j) (v : c*f*k=e*d*l) (cp : 0<c) (dp : 0<d) :
    a*f*(i*k)=e*b*(l*j) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos cp dp)
  calc
    c*d*(a*f*(i*k)) = a*d*i*(c*f*k) := by ac_rfl
    _ = c*b*j*(e*d*l) := by rw [u,v]
    _ = _ := by ac_rfl

theorem reverse_time (d : Distinct V) {p q : α → Nat} (ok : Balanced V T p q)
    (pos : ∀ x, 0<p x) (den : ∀ x, 0<q x) (t : Nat) :
    Balanced V (atTime V T t) p q := by
  induction t with
  | zero =>
    intro x _ y _
    rw [atTime]
    by_cases e : x=y
    · subst y; rfl
    rw [u_zero e,u_zero (Ne.symm e),Nat.mul_zero,Nat.mul_zero]
  | succ t ih =>
    intro x a y b
    rw [ending d T t b a,atTime,mul_sum,mul_sum]
    apply same_sum
    intro z m
    exact reverse_aux (ok x a z m) (ih z m y b) (pos z) (den z)

-- 若零温时只能下降或留在原地，则到更高能量的逐拍质量确为零。
theorem frozen_time {e : α → Nat}
    (frozen : ∀ x∈V, ∀ y∈V, 0<T x y → e y≤e x) (t : Nat)
    (a : x∈V) (b : y∈V) (p : 0<atTime V T t x y) : e y≤e x := by
  induction t generalizing x with
  | zero =>
    by_cases h : x=y
    · subst y; exact Nat.le_refl _
    rw [atTime,u_zero h] at p
    omega
  | succ t ih =>
    by_cases eq : e y≤e x
    · exact eq
    have r : atTime V T (t+1) x y=0 := by
      rw [atTime]
      apply blank_sum
      intro z m
      rcases Nat.eq_zero_or_pos (T x z) with u|u
      · rw [u,Nat.zero_mul]
      rcases Nat.eq_zero_or_pos (atTime V T t z y) with h|h
      · rw [h,Nat.mul_zero]
      exact (eq (Nat.le_trans (ih m h) (frozen x a z m u))).elim
    omega

#print axioms reverse_time

end
end Geo.Basin.Temp

