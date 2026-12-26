-- SPDX-License-Identifier: MIT
-- 两簇数字在起终盘内部各占相同行。中途左簇移动一行而右簇尚未动，形成 m² 个来回翻转的数对。
import PayerEngraved
import PayerReading
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Comb
open Payer Axis
variable {n m i j : Nat} {v : Bool} {u y : Normal n} {α β : Number n}

def group (F : Fin m → Number n) (x : Number n) :=
  decide (x ∈ (Belt.indices m).map F)

theorem members {F : Fin m → Number n} (h : ∀ i j,F i=F j → i=j) :
    m≤((labels n).filter (group F)).length := by
  have len : ((Belt.indices m).map F).length ≤ ((labels n).filter (group F)).length :=
    length_le (mapped_fresh h (Belt.index_fresh m)) (fun x hx =>
      List.mem_filter.mpr ⟨complete_labels n x,decide_eq_true hx⟩)
  rwa [List.length_map,Belt.index_size] at len

theorem index_of {F : Fin m → Number n} (h : group F α=true) : ∃ i,F i=α := by
  obtain ⟨i,_,e⟩ := List.mem_map.mp (of_decide_eq_true h)
  exact ⟨i,e⟩

def Tagged (n : Nat) (u y : Normal n) (v : Bool) (m i : Nat) (α : Number n) :=
  (rowGoal n).1 α=origin n v i ∧ u.1 α=advance n v i ∧
    y.1 α=(if i<m then advance n v i else origin n v i)

theorem same_tag (a : Tagged n u y v m i α) (b : Tagged n u y v m j α) : i=j := by
  have eq := a.1.symm.trans b.1
  simp only [origin,actual,stripCol,Prod.mk.injEq] at eq
  omega

theorem order_marks (filled : Filled n y) (a : Tagged n u y v m i α)
    (b : Tagged n u y v m j β) (lo : i<m) (high : m<j) :
    (code n true v u α<code n true v u β ∧ code n true v y β<code n true v y α ∧
      code n true v (rowGoal n) α<code n true v (rowGoal n) β) ∨
    (code n true v u β<code n true v u α ∧ code n true v y α<code n true v y β ∧
      code n true v (rowGoal n) β<code n true v (rowGoal n) α) := by
  obtain ⟨a0,a1,a2⟩ := a
  obtain ⟨b0,b1,b2⟩ := b
  rw [if_pos lo] at a2
  rw [if_neg (by omega)] at b2
  cases v with
  | false =>
    left
    refine ⟨?_,rank_lt true false (filled.1.labeled β) (filled.1.labeled α) ?_,?_⟩
    · simp [Axis.code,keys,rank,mainAxis,a1,b1,advance,actual,stripCol]
      omega
    · simp [mainAxis,a2,b2,origin,advance,actual]
      omega
    · simp [Axis.code,keys,rank,mainAxis,a0,b0,origin,actual,stripCol]
      omega
  | true =>
    right
    refine ⟨?_,rank_lt true true (filled.1.labeled α) (filled.1.labeled β) ?_,?_⟩
    · simp [Axis.code,keys,rank,mainAxis,a1,b1,advance,actual,stripCol]
      omega
    · simp [mainAxis,a2,b2,origin,advance,actual]
      omega
    · simp [Axis.code,keys,rank,mainAxis,a0,b0,origin,actual,stripCol]
      omega

theorem cluster_order (filled : Filled n y) (large : n-1≤m*m)
    (available : ∀ i, i≤2*m → i≠m → ∃ α, Tagged n u y v m i α) :
    Reversal n u y v := by
  obtain ⟨L,hL⟩ := Classical.axiomOfChoice
    (fun i : Fin m => available i.val (by omega) (by omega))
  obtain ⟨R,hR⟩ := Classical.axiomOfChoice
    (fun i : Fin m => available (i.val+m+1) (by omega) (by omega))
  have left : ∀ i j, L i=L j → i=j := by
    intro i j e
    have t := hL i
    rw [e] at t
    exact Fin.ext (same_tag t (hL j))
  have right : ∀ i j, R i=R j → i=j := by
    intro i j e
    have t := hR i
    rw [e] at t
    have eq := same_tag t (hR j)
    exact Fin.ext (by omega)
  refine ⟨group L,group R,?_,Nat.le_trans large (Nat.mul_le_mul (members left) (members right))⟩
  intro α β inc dec
  obtain ⟨i,rfl⟩ := index_of inc
  obtain ⟨j,rfl⟩ := index_of dec
  exact order_marks filled (hL i) (hR j) i.isLt (by omega)

#print axioms members
#print axioms order_marks
#print axioms cluster_order
end Geo.Comb
