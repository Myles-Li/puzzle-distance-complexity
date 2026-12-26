-- SPDX-License-Identifier: MIT
-- 乘法与三次函数在比较中的离散凸性。将三次函数在负半轴延续为零以便全域处理。
import CutDigits
set_option maxHeartbeats 1700000
namespace LiteralLength
variable {x y : Int} {D : Int → Int}

def cube (x : Int) : Int := if x<0 then 0 else x^3

theorem cube_slope (x : Int) :
    slope cube x=if x<0 then 0 else 3*(x*x)+3*x+1 := by
  unfold slope cube
  by_cases lo : x<0
  · by_cases left : x+1<0
    · rw [if_pos lo,if_pos lo,if_pos left];rfl
    rw [if_pos lo,if_pos lo,if_neg left,show x+1=0 by omega]
    decide
  rw [if_neg lo,if_neg lo,if_neg (by omega)]
  rw [show (x+1)^3=(x+1)*(x+1)*(x+1) by simp [Int.pow_succ,show (x+1)^0=(1:Int) by rfl],
    show x^3=x*x*x by simp [Int.pow_succ,show x^0=(1:Int) by rfl]]
  simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one]
  omega

theorem cube_rising (L U : Int) : Rising cube L U := by
  intro x y _ xy _
  rw [cube_slope,cube_slope]
  by_cases left : x<0
  · rw [if_pos left]
    split
    · exact Int.le_refl _
    rename_i ok
    have := Int.mul_nonneg (show 0≤y by omega) (show 0≤y by omega)
    omega
  rw [if_neg left,if_neg (by omega)]
  have a := Int.mul_le_mul_of_nonneg_left xy (show 0≤x by omega)
  have b := Int.mul_le_mul_of_nonneg_right xy (show 0≤y by omega)
  omega

theorem linear_rising (e L U : Int) : Rising (fun x => e*x) L U := by
  intro x y _ _ _
  simp only [slope,Int.mul_add,Int.mul_one]
  omega

def sign (neg : Bool) : Int := if neg then -1 else 1

theorem sign_nz (neg : Bool) : sign neg≠0 := by cases neg <;>decide

theorem shape_sign (neg : Bool) (h : ∀ L U, Rising D L U) :
    ∀ L U, Shape (fun x => sign neg*D x) L U := by
  intro L U
  cases neg with
  | false =>
    apply Or.inl
    simp only [sign,Bool.false_eq_true,if_false,Int.one_mul]
    exact h L U
  | true =>
    apply Or.inr
    intro x y l eq r
    have p := h L U x y l eq r
    simp only [slope,sign,if_true,Int.neg_mul,Int.one_mul] at *
    omega

end LiteralLength
#print axioms LiteralLength.cube_rising
