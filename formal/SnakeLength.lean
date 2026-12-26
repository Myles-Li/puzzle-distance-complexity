-- SPDX-License-Identifier: MIT
-- 无论启用多少关口，外圈长度不变。这一性质允许在输出盘自己的 M 上定阈值。
import SnakeMake
namespace MDStair.Snake
open ClearRows Parking OptimalSearch Belt.Reversed MDPad Grid
variable {n N a m : Nat}

def price (N : Nat) := (4*N-2)+rows N*(2*N-4+4*cols N)

theorem rack_length (r : Int) (m : Nat) : (rack r m).length=11*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [rack,List.length_append,ih]
    change 11*m+11=_
    omega

theorem bar_length (r : Int) (w : 9*m+3≤N) :
    (bars r N m).length=N-3+2*m := by
  rw [bars,List.length_append,rack_length,east,run_length]
  omega

theorem pair_length (r : Int) (w : 9*m+3≤N) :
    (pair r N m).length=2*(N-2+2*m+9) := by
  simp only [pair,goR,goL,upLine,List.length_append,List.length_cons,
    List.length_reverse,bar_length _ w,run_length]
  omega

theorem ladd_length (w : 9*m+3≤N) (a : Nat) :
    (ladd N m a).length=a*(2*N-4+4*m)+18*a := by
  induction a with
  | zero => simp [ladd]
  | succ a ih =>
    rw [ladd,List.length_append,pair_length _ w,ih,Nat.succ_mul a (2*N-4+4*m)]
    omega

theorem cost (f : Fit n N) : (route n N).length+1=price N := by
  have b := f.big
  have s := f.small
  have r : 18*rows N+1≤N := by unfold rows; omega
  have e : (bends n N).length=3 := rfl
  change (corner N::route n N).length=_
  rw [←split f]
  simp only [around,front,body,left,top,right,rowsOf,floor,west,upLine,east,downLine,
    List.length_append,run_length,e,ladd_length f.space.1,price]
  omega

theorem price_bound (h : 1024≤N) : 10*price N≤N*N := by
  have r : 28*rows N≤N := by unfold rows; omega
  have c : 10*(2*N-4+4*cols N)≤24*N := by unfold cols; omega
  have u := Nat.mul_le_mul r c
  rw [Nat.mul_mul_mul_comm,←Nat.mul_assoc N 24, Nat.mul_comm N 24,Nat.mul_assoc 24] at u
  have b := Nat.mul_le_mul_right N h
  unfold price
  omega

#print axioms cost
#print axioms price_bound
end MDStair.Snake

