-- 仅按逐位布线把重量比较投影到滑块固定目标的尺寸阈值。采用不依赖素数的刻度。
import sparse.CubeGap
import sparse.PipelineCost
namespace WeightProjection
open SharedLine CubeGap

abbrev Bits := Nat → Nat
def Binary (m : Nat) (x : Bits) := ∀ i, i < m → x i ≤ 1

def Q (m : Nat) := m*m+1
def G (m : Nat) := Q m*(m+1)
def f (m i : Nat) := mark (2*G m) (Q m) i
def pitch (m r : Nat) := 4*m+4*r+128
def base (m r : Nat) := 2^pitch m r
def H (m r : Nat) := (4*r+24)*(8*G m)
def S (m r : Nat) := H m r - 16*G m
def E (m r : Nat) := H m r + 2*S m r
def P (m r : Nat) := base m r ^ H m r
def U (m r : Nat) := base m r ^ E m r

variable {m r i j a b : Nat}

theorem sq (hi : i < m) : i*i < Q m := Nat.lt_succ_of_le
  (Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.le_of_lt hi))

theorem sizeG (m : Nat) : 0 < G m := Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)

theorem mark_band (hi : i < m) : 2*G m ≤ f m i ∧ f m i < 3*G m := by
  have lt := sq hi
  have z := Nat.mul_le_mul_left (Q m) (Nat.le_of_lt hi)
  have e : G m = Q m*m + Q m := Nat.mul_succ _ _
  unfold f mark
  have nn := Nat.zero_le (Q m*i)
  have pp := Nat.zero_le (i*i)
  omega

theorem mark_lt (h : i < j) (hj : j < m) : f m i < f m j := by
  have a := sq (Nat.lt_trans h hj)
  have b := Nat.mul_le_mul_left (Q m) (show i+1 ≤ j from h)
  rw [Nat.mul_succ] at b
  have c := Nat.zero_le (j*j)
  unfold f mark
  omega

theorem height (m r : Nat) :
    192*G m ≤ H m r ∧ S m r + 16*G m = H m r ∧ E m r + 32*G m = 3*H m r := by
  have lb := Nat.mul_le_mul_right (8*G m) (show 24 ≤ 4*r+24 by omega)
  change 24*(8*G m) ≤ H m r at lb
  unfold E S
  omega

theorem mark_pos (hi : i < m) : 1 ≤ f m i := by
  have := (mark_band hi).1; have := sizeG m; omega

theorem mark_small (hi : i < m) (r : Nat) : f m i < S m r := by
  have := height m r;have := mark_band hi;have := sizeG m;omega

theorem pow2_lower (m : Nat) : m+1 ≤ 2^m := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ];omega

theorem base_lower (m r : Nat) : 2 ≤ base m r := by
  have p := pow2_lower (pitch m r)
  change pitch m r+1 ≤ base m r at p
  unfold pitch at p
  omega

theorem base_pos (m r : Nat) : 0 < base m r := Nat.lt_of_lt_of_le (by decide : 0<2) (base_lower m r)

theorem big (m r : Nat) : 17*((m+1)^3) < base m r := by
  have e := Nat.pow_le_pow_left (pow2_lower m) 3
  rw [←Nat.pow_mul] at e
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show 5+m*3 ≤ pitch m r by unfold pitch;omega)
  rw [Nat.pow_add,show 2^5=32 by decide] at b
  change 32*2^(m*3) ≤ base m r at b
  have u : 0<(m+1)^3 := Nat.pow_pos (by omega)
  omega

theorem pow_pos (m r z : Nat) : 0 < base m r ^ z := Nat.pow_pos (base_pos m r)

theorem powers (h : i ≤ j) (m r : Nat) : base m r ^ i ≤ base m r ^ j :=
  Nat.pow_le_pow_right (base_pos m r) h

end WeightProjection
