-- SPDX-License-Identifier: MIT
-- 给定两种互异的高位选择，两个自由位区间必有其一整体在前。
import CutChoose
set_option maxHeartbeats 1500000
namespace LiteralLength
variable {r p q t m s i j : Nat} {F : Field} {x y z : Int}

def Apart (F : Field) (s r : Nat) (x y : Int) :=
  x+highEnd F s r < y+lowEnd F s r ∨ y+highEnd F s r < x+lowEnd F s r

theorem left_end (F : Field) (s r : Nat) : Within F s r (lowEnd F s r) := by
  have := start F s r
  unfold Within at *
  omega

theorem right_end (F : Field) (s r : Nat) : Within F s r (highEnd F s r) := by
  have := start F s r
  unfold Within at *
  omega

theorem Apart.translate (h : Apart F s r x y) (z : Int) :
    Apart F s r (z+x) (z+y) := by unfold Apart at *;omega

theorem mixed (ord : Ordered F s q) (fit : r+p<q)
    (hi : i<choose p (t+1)) (hj : j<choose p t) :
    Apart F s r (value F s (select r p (t+1) i)) (read F s (r+p)+value F s (select r p t j)) := by
  have a := inside F s r hi _ (left_end F s r)
  have b := inside F s r hi _ (right_end F s r)
  have c := inside F s r hj _ (left_end F s r)
  have d := inside F s r hj _ (right_end F s r)
  have split := splitRange (ord.dom fit)
  unfold Within at a b c d
  unfold Apart
  omega

theorem disjoint (ord : Ordered F s q) (fit : r+p≤q)
    (hi : i<choose p t) (hj : j<choose p t) (lt : i<j) :
    Apart F s r (value F s (select r p t i)) (value F s (select r p t j)) := by
  induction p generalizing t i j with
  | zero =>
    cases t <;> rw [choose] at hj <;>omega
  | succ p ih =>
    cases t with
    | zero => rw [choose] at hj;omega
    | succ t =>
      rw [choose] at hi hj
      rw [select,select]
      by_cases top : j<choose p (t+1)
      · rw [if_pos top,if_pos (by omega)]
        exact ih (by omega) (by omega) top lt
      rw [if_neg top]
      by_cases low : i<choose p (t+1)
      · rw [if_pos low,value]
        exact mixed ord (by omega) low (by omega)
      rw [if_neg low,value,value]
      exact (ih (t:=t) (i:=i-choose p (t+1)) (j:=j-choose p (t+1))
        (by omega) (by omega) (by omega) (by omega)).translate _
end LiteralLength
#print axioms LiteralLength.disjoint
