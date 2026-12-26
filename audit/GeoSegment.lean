-- SPDX-License-Identifier: MIT
-- 空格沿同一行或同一列直走。沿途每块牌向起点平移一格，起点本身不计费。
import GeoFlow
set_option maxHeartbeats 900000
open ClearRows Parking OptimalSearch
namespace Geo

def line (a b : XY) : Flow := fun z =>
  if a.1=b.1 ∧ z.1=a.1 ∧ a.2<z.2 ∧ z.2≤b.2 then ⟨(z.1,z.2-1),1⟩
  else if a.1=b.1 ∧ z.1=a.1 ∧ b.2≤z.2 ∧ z.2<a.2 then ⟨(z.1,z.2+1),1⟩
  else if a.2=b.2 ∧ z.2=a.2 ∧ a.1<z.1 ∧ z.1≤b.1 then ⟨(z.1-1,z.2),1⟩
  else if a.2=b.2 ∧ z.2=a.2 ∧ b.1≤z.1 ∧ z.1<a.1 then ⟨(z.1+1,z.2),1⟩
  else ⟨z,0⟩

variable {n : Nat} {a b : XY} {r x y t : Int}

theorem line_right (h : x≤y) (z : XY) :
    line (r,x) (r,y) z =
      if z.1=r ∧ x<z.2 ∧ z.2≤y then ⟨(z.1,z.2-1),1⟩ else ⟨z,0⟩ := by
  simp only [line,true_and]
  repeat' first | rfl | omega | split

theorem line_left (h : y≤x) (z : XY) :
    line (r,x) (r,y) z =
      if z.1=r ∧ y≤z.2 ∧ z.2<x then ⟨(z.1,z.2+1),1⟩ else ⟨z,0⟩ := by
  simp only [line,true_and]
  repeat' first | rfl | omega | split

theorem line_down (h : x≤y) (z : XY) :
    line (x,r) (y,r) z =
      if z.2=r ∧ x<z.1 ∧ z.1≤y then ⟨(z.1-1,z.2),1⟩ else ⟨z,0⟩ := by
  simp only [line,true_and]
  repeat' first | rfl | omega | split

theorem line_up (h : y≤x) (z : XY) :
    line (x,r) (y,r) z =
      if z.2=r ∧ y≤z.1 ∧ z.1<x then ⟨(z.1+1,z.2),1⟩ else ⟨z,0⟩ := by
  simp only [line,true_and]
  repeat' first | rfl | omega | split

@[simp] theorem line_same (a : XY) : line a a=unit := by
  funext z
  simp only [line,unit]
  repeat' first | rfl | omega | split

theorem line_adj (h : Adj a b) (z : XY) :
    line a b z = if z=b then ⟨a,1⟩ else ⟨z,0⟩ := by
  by_cases e : z=b
  · subst z
    rw [if_pos rfl]
    unfold line Adj at *
    split <;> repeat' first | omega | split
    all_goals apply congrArg (fun p => Token.mk p 1)
    all_goals apply Prod.ext <;> simp only <;> omega
  rw [if_neg e]
  have diff : z.1 ≠ b.1 ∨ z.2 ≠ b.2 := by
    by_cases p : z.1=b.1
    · exact Or.inr (fun q => e (Prod.ext p q))
    exact Or.inl p
  unfold line
  unfold Adj at h
  repeat' first | rfl | omega | split

end Geo
#print axioms Geo.line_adj
