-- SPDX-License-Identifier: MIT
-- 同时沿两轴平移半圈的可达盘恰需 m⌊n/2⌋+n⌊m/2⌋ 步。
import RectPotential
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
namespace Rect
open P
variable {m n k : Nat}

def iter (p : P (Fin n)) : Nat → P (Fin n)
  | 0 => 1
  | t+1 => p*iter p t

theorem iter_val (hn : 2 ≤ n) (t : Nat) (ht : t≤n) (x : Fin n) :
    (iter (rot hn) t x).val=TorusSweep.roll n x.val t := by
  induction t with
  | zero => exact (TorusSweep.roll_zero x.isLt).symm
  | succ t ih =>
    change TorusSweep.next n (iter (rot hn) t x).val=_
    rw [ih (by omega),TorusSweep.roll_step x.isLt (by omega)]

def half (h : 2 ≤ n) := iter (rot h) (n/2)

theorem half_cyc (h : 2 ≤ n) (x : Fin n) : cyc x (half h x)=n/2 := by
  unfold cyc half
  rw [iter_val h _ (by omega)]
  unfold TorusSweep.time TorusSweep.roll
  split <;> split <;> split <;> omega

theorem single_power (hn : 2 ≤ n) (i : Fin m) (t : Nat) :
    Steps t (R i (iter (rot hn) t)) := by
  induction t with
  | zero => rw [iter,R_one]; exact .nil
  | succ t ih => rw [iter,R_mul]; exact .snoc ih (.right _ hn)

theorem all_power (hn : 2 ≤ n) (m t : Nat) :
    Steps (m*t) (rows (fun _ : Fin m => iter (rot hn) t)) := by
  let r := iter (rot hn) t
  let A (k : Nat) (i : Fin m) := if i.val<k then r else 1
  have aux (k : Nat) (hk : k≤m) : Steps (k*t) (rows (A k)) := by
    induction k with
    | zero =>
      have e : rows (A 0)=1 := by apply P.ext; intro x; simp [A,Nat.not_lt_zero]
      rw [e,Nat.zero_mul]
      exact .nil
    | succ k ih =>
      let i : Fin m := ⟨k,by omega⟩
      have e : rows (A (k+1)) = R i r * rows (A k) := by
        apply P.ext; rintro ⟨a,b⟩
        by_cases eq : a=i
        · subst a; simp [R_app,A,i]
        have ne : a.val≠k := fun e => eq (Fin.ext e)
        have iff : a.val<k+1 ↔ a.val<k := by omega
        simp [R_app,eq,A,iff]
      rw [e,Nat.succ_mul k]
      exact (ih (by omega)).cat (single_power hn i t)
  have eq : A m=(fun _ : Fin m => r) := by funext i; simp [A]
  have w := aux m (Nat.le_refl _)
  rw [eq] at w
  exact w

def shifted (hm : 2 ≤ m) (hn : 2 ≤ n) : Board m n :=
  cols (fun _ => half hm) * rows (fun _ => half hn)
def span (m n : Nat) := m*(n/2)+n*(m/2)

theorem shifted_word (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Steps (span m n) (shifted hm hn) :=
  (all_power hn m (n/2)).cat (all_power hm n (m/2)).transpose

theorem shifted_energy (hm : 2 ≤ m) (hn : 2 ≤ n) :
    energy (shifted hm hn)=span m n*(m*n) := by
  have x : dx (shifted hm hn)=m*(n*(n/2)) := by
    simp only [dx,mass,shifted,mul_apply,rows_apply,cols_apply,half_cyc,total_const]
  have y : dy (shifted hm hn)=m*(n*(m/2)) := by
    simp only [dy,mass,shifted,mul_apply,rows_apply,cols_apply,half_cyc,total_const]
  unfold energy span
  rw [x,y,Nat.add_mul]
  have ax : m*(n*(n/2))*m=m*(n/2)*(m*n) := by
    rw [Nat.mul_comm n (n/2),← Nat.mul_assoc m (n/2),Nat.mul_assoc,Nat.mul_comm n m]
  have ay : m*(n*(m/2))*n=n*(m/2)*(m*n) := by
    rw [Nat.mul_comm m (n*(m/2)),Nat.mul_assoc]
  rw [ax,ay]

theorem shifted_min (hm : 2 ≤ m) (hn : 2 ≤ n) (h : Steps k (shifted hm hn)) :
    span m n ≤ k := by
  have e := energy_bound h
  rw [shifted_energy] at e
  by_cases hk : span m n≤k
  · exact hk
  have pos : 0<m*n := Nat.mul_pos (by omega) (by omega)
  have bad := Nat.mul_lt_mul_of_pos_right (show k<span m n by omega) pos
  omega

theorem span_bound (hm : 2 ≤ m) (hn : 2 ≤ n) : 2*(m*n)≤3*span m n := by
  have a := Nat.mul_le_mul_left m (show n ≤ 3*(n/2) by omega)
  have b := Nat.mul_le_mul_left n (show m ≤ 3*(m/2) by omega)
  rw [Nat.mul_left_comm m 3] at a
  rw [Nat.mul_left_comm n 3,Nat.mul_comm n m] at b
  unfold span; omega

end Rect
#print axioms Rect.shifted_word
#print axioms Rect.shifted_min
#print axioms Rect.span_bound
