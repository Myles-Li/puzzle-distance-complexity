/-
SPDX-License-Identifier: MIT
以正整数分母写权重。至多 j 个闭环根的截断计数，用完整生成函数控制。
所有分组和乘方均在 Nat 内进行。
-/
import BasinRoots
namespace Geo.Basin.Cold
set_option maxHeartbeats 1500000
variable {X Y u j t b n L A B d h : Nat}

theorem add_eq {a b c d : Nat} (e : a=c) (f : b=d) : a+b=c+d := by rw [e,f]

theorem ball_weight (le : X≤Y) (u j : Nat) :
    Y^u * (ball u j * X^j) ≤ (X+Y)^u * Y^j := by
  induction u generalizing j with
  | zero => simpa [ball] using Nat.pow_le_pow_left le j
  | succ u ih =>
    cases j with
    | zero => simpa [ball_zero] using Nat.pow_le_pow_left (Nat.le_add_left Y X) (u+1)
    | succ j =>
      calc
        Y^(u+1)*(ball (u+1) (j+1)*X^(j+1))
            = Y*(Y^u*(ball u (j+1)*X^(j+1))) + Y*X*(Y^u*(ball u j*X^j)) := by
              rw [ball,Nat.pow_succ Y,Nat.pow_succ X,Nat.add_mul,Nat.mul_add]
              apply add_eq <;> ac_rfl
        _ ≤ Y*((X+Y)^u*Y^(j+1)) + Y*X*((X+Y)^u*Y^j) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih _)) (Nat.mul_le_mul_left _ (ih _))
        _ = (X+Y)^(u+1)*Y^(j+1) := by
          rw [Nat.pow_succ (X+Y),Nat.pow_succ Y,Nat.mul_add,Nat.add_mul,Nat.add_comm]
          apply add_eq <;> ac_rfl

theorem product_step (small : 2*t*X≤Y) :
    (Y+2*t*X)*(X+Y) ≤ Y*(Y+2*(t+1)*X) := by
  have h := Nat.mul_le_mul_right X small
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add, Nat.mul_succ 2 t,
      Nat.add_mul,Nat.mul_add,Nat.mul_add]
  have e : 2*t*X*Y=Y*(2*t*X) := Nat.mul_comm _ _
  have g : Y*(2*X)=Y*X+Y*X := by rw [Nat.two_mul,Nat.mul_add]
  omega


theorem product_chunk (small : 2*t*X≤Y) (pos : 0<Y) :
    (X+Y)^t ≤ 2*Y^t := by
  have strong : (X+Y)^t *Y ≤ Y^t*(Y+2*t*X) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have reduce := Nat.mul_le_mul_right X (Nat.mul_le_mul_left 2 (Nat.le_succ t))
      have close := Nat.le_trans reduce small
      calc
        (X+Y)^(t+1)*Y = ((X+Y)^t*Y)*(X+Y) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (Y^t*(Y+2*t*X))*(X+Y) := Nat.mul_le_mul_right _ (ih close)
        _ = Y^t*((Y+2*t*X)*(X+Y)) := Nat.mul_assoc _ _ _
        _ ≤ Y^t*(Y*(Y+2*(t+1)*X)) := Nat.mul_le_mul_left _ (product_step close)
        _ = Y^(t+1)*(Y+2*(t+1)*X) := by rw [Nat.pow_succ]; ac_rfl
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    Y*(X+Y)^t = (X+Y)^t*Y := Nat.mul_comm _ _
    _ ≤ Y^t*(Y+2*t*X) := strong
    _ ≤ Y^t*(2*Y) := Nat.mul_le_mul_left _ (by omega)
    _ = Y*(2*Y^t) := by ac_rfl

theorem covering (small : 2*t*X≤Y) (pos : 0<Y) (cover : u≤t*b) :
    (X+Y)^u ≤ 2^b*Y^u := by
  let g := t*b-u
  have pad : g+u=t*b := by dsimp [g]; omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=g) pos)
  calc
    Y^g*(X+Y)^u ≤ (X+Y)^g*(X+Y)^u :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
    _ = ((X+Y)^t)^b := by rw [←Nat.pow_add,pad,Nat.pow_mul]
    _ ≤ (2*Y^t)^b := Nat.pow_le_pow_left (product_chunk small pos) _
    _ = Y^g*(2^b*Y^u) := by
      rw [Nat.mul_pow,←Nat.pow_mul,←pad,Nat.pow_add]
      ac_rfl

theorem discounted (small : 2*t*X≤Y) (pos : 0<Y) (le : X≤Y)
    (cover : u≤t*b) (j : Nat) :
    ball u j * X^j ≤ 2^b*Y^j := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=u) pos)
  calc
    Y^u*(ball u j*X^j) ≤ (X+Y)^u *Y^j := ball_weight le _ _
    _ ≤ (2^b*Y^u)*Y^j := Nat.mul_le_mul_right _ (covering small pos cover)
    _ = Y^u*(2^b*Y^j) := by ac_rfl

#print axioms discounted
end Geo.Basin.Cold
