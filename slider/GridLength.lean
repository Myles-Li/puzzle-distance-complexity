-- SPDX-License-Identifier: MIT
import Coarse

/-!
整数单位格放大后的分离。不在格点附近而彼此靠近的两点，
只能来自同一条单位边。允许原点到 (1,1) 的特殊双阶梯。
-/
namespace Grid
open TileCharge Coarse

structure Scale where
  L : Int
  R : Int
  thick : 100 ≤ R
  wide : 20*R ≤ L

namespace Scale
variable (b : Scale)

def row (n : Int) := b.L*n
def spot (p : Cell) : Cell := (b.row p.1,b.row p.2)
def Range (n x : Int) := b.row n - 12 ≤ x ∧ x ≤ b.row n + b.L + 12
def Line (n x : Int) := b.row n - 12 ≤ x ∧ x ≤ b.row n + 12
def Deep (n x : Int) := b.row n + 2*b.R < x ∧ x + 2*b.R < b.row n + b.L
def Close (p x : Cell) (c : Int) :=
  b.row p.1 - c ≤ x.1 ∧ x.1 ≤ b.row p.1 + c ∧
  b.row p.2 - c ≤ x.2 ∧ x.2 ≤ b.row p.2 + c

theorem row_next (n : Int) : b.row (n+1) = b.row n + b.L := by
  simp [row,Int.mul_add]

theorem row_zero : b.row 0 = 0 := by simp [row]
theorem row_one : b.row 1 = b.L := by simp [row]

theorem positive : 0 < b.L := by
  have := b.thick
  have := b.wide
  omega

theorem step {n m : Int} (lt : n < m) : b.row n + b.L ≤ b.row m := by
  rw [← row_next]
  exact Int.mul_le_mul_of_nonneg_left (by omega) (by have := b.positive; omega)

theorem snap {n m : Int} (lo : b.row n < b.row m + b.L)
    (hi : b.row m < b.row n + b.L) : n = m := by
  by_cases less : n < m
  · have := b.step less
    omega
  by_cases more : m < n
  · have := b.step more
    omega
  omega

theorem snap2 {n m : Int} (lo : b.row n < b.row m + b.L)
    (hi : b.row m < b.row n + 2*b.L) : m = n ∨ m = n+1 := by
  by_cases less : m < n
  · have := b.step less
    omega
  by_cases more : n+1 < m
  · have t := b.step more
    rw [row_next] at t
    omega
  omega

variable {b : Scale} {n m x y : Int}
theorem Line.nearby (h : b.Line n x)
    (lo : b.row m - 9*b.R ≤ x) (hi : x ≤ b.row m + 9*b.R) : m = n := by
  have := b.wide
  have := b.thick
  unfold Line at h
  apply b.snap <;> omega

theorem Range.nearby (h : b.Range n x)
    (lo : b.row m - 9*b.R ≤ x) (hi : x ≤ b.row m + 9*b.R) :
    m = n ∨ m = n+1 := by
  have := b.wide
  have := b.thick
  unfold Range at h
  apply b.snap2 <;> omega

theorem Deep.interior (h : b.Deep n x) (r : b.Range m y)
    (lo : y ≤ x + b.R) (hi : x ≤ y + b.R) : n = m := by
  unfold Deep at h
  unfold Range at r
  have := b.thick
  apply b.snap <;> omega

theorem Deep.not_line (h : b.Deep n x)
    (lo : b.row m ≤ x + b.R + 40) (hi : x ≤ b.row m + b.R + 40) : False := by
  have := b.thick
  unfold Deep at h
  by_cases le : m ≤ n
  · have step := b.step (n := m) (m := n+1) (by omega)
    rw [row_next] at step
    omega
  have step := b.step (n := n) (m := m) (by omega)
  omega

theorem Line.equal (a : b.Line n x) (c : b.Line m y)
    (lo : y ≤ x + b.R) (hi : x ≤ y + b.R) : n = m := by
  have := b.thick
  have := b.wide
  unfold Line at a c
  apply b.snap <;> omega

variable {p q z w : Cell}

theorem Close.mono {c d : Int} (h : b.Close p z c) (le : c ≤ d) :
    b.Close p z d := by unfold Close at *; omega

theorem Close.unique (h : b.Close p z (4*b.R)) (g : b.Close q z (9*b.R)) : p = q := by
  have := b.thick
  have := b.wide
  unfold Close at *
  apply Prod.ext <;> apply b.snap <;> omega

theorem Close.next (h : b.Close p z (3*b.R)) (near : (MD z w : Int) ≤ b.R) :
    b.Close p w (4*b.R) := by unfold Close MD at *; omega

-- 一条规范方向的单位边。横纵边留 12 格横向余度，供开关接缝使用。
def Fits (b : Scale) (p q z : Cell) :=
  (q = eastOf p ∧ b.Range p.1 z.1 ∧ b.Line p.2 z.2) ∨
  (q = southOf p ∧ b.Line p.1 z.1 ∧ b.Range p.2 z.2) ∨
  (p = source ∧ q = elbow ∧ b.Range 0 z.1 ∧ b.Range 0 z.2 ∧
    z.1 ≤ z.2+23 ∧ z.2 ≤ z.1+23)

theorem Fits.pin {r : Cell} (fit : b.Fits p q z) (h : b.Close r z (9*b.R)) :
    r = p ∨ r = q := by
  obtain ⟨l,u,t,s⟩ := h
  rcases fit with ⟨eq,rx,ry⟩ | ⟨eq,rx,ry⟩ | ⟨ep,eq,rx,ry,le,ge⟩
  · have y := ry.nearby t s
    rcases rx.nearby l u with e | e
    · exact .inl (Prod.ext e y)
    exact .inr (by rw [eq]; exact Prod.ext e y)
  · have x := rx.nearby l u
    rcases ry.nearby t s with e | e
    · exact .inl (Prod.ext x e)
    exact .inr (by rw [eq]; exact Prod.ext x e)
  · subst p q
    have thick := b.thick
    have wide := b.wide
    have both := rx.nearby l u
    have yes := ry.nearby t s
    rcases both with x | x <;> rcases yes with y | y
    · exact .inl (Prod.ext x y)
    · simp [x,y,row_zero,row_one] at l u t s
      omega
    · simp [x,y,row_zero,row_one] at l u t s
      omega
    exact .inr (Prod.ext x y)

#print axioms Fits.pin
#print axioms Close.unique

end Scale
end Grid
