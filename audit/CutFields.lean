-- SPDX-License-Identifier: MIT
-- 位按源变量标号。常量位不贡献系数，取反位贡献对应的负权。
import CutSum
set_option maxHeartbeats 900000
namespace LiteralLength

abbrev Wire := Option (Nat × Bool)
abbrev Field := Nat → Wire

def useBit (w : Wire) (i : Nat) : Nat :=
  match w with
  | none => 0
  | some (j,_) => if j=i then 1 else 0

def bitValue (w : Wire) (i e : Nat) : Int :=
  match w with
  | none => 0
  | some (j,b) => if j=i then (if b then -(2^e:Int) else (2^e:Int)) else 0

def coeff (F : Field) (i : Nat) : Nat → Int
  | 0 => 0
  | s+1 => coeff F i s + bitValue (F s) i s

def count (F : Field) (i s : Nat) := sum s (fun e => useBit (F e) i)

def charge (w v : Wire) (i j d e f : Nat) : Nat :=
  useBit w i * (if e+f<d then 2^(e+f) else 0) * useBit v j

def low (F G : Field) (i j d s u : Nat) : Nat :=
  sum s (fun e => sum u (fun f => charge (F e) (G f) i j d e f))

theorem single (w : Wire) (n : Nat) : sum n (fun i => useBit w i)≤1 := by
  rcases w with _|⟨j,_⟩
  · rw [show (fun i => useBit none i)=(fun _ => 0) from rfl,zeros];decide
  change sum n (fun i => if j=i then 1 else 0)≤1
  rw [lone]; split <;> decide

theorem width (F : Field) (s n : Nat) : sum n (fun i => count F i s)≤s := by
  unfold count
  rw [sum_comm]
  have h := sum_le (n:=s) (g:=fun _ => 1) (fun e _ => single (F e) n)
  rwa [const,Nat.mul_one] at h

theorem one (w : Wire) (G : Field) (i d e u n : Nat) :
    sum n (fun j => sum u (fun f => charge w (G f) i j d e f))≤
    2^d*useBit w i := by
  rw [sum_comm,Nat.mul_comm]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (scale e d u))
  rw [←sum_mul]
  apply sum_le
  intro f _
  unfold charge
  rw [sum_mul]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (single (G f) n)) (Nat.le_of_eq (Nat.mul_one _))

theorem capacity (F G : Field) (i d s u n : Nat) :
    sum n (fun j => low F G i j d s u)≤2^d*count F i s := by
  unfold low count
  rw [sum_comm,←sum_mul]
  exact sum_le (fun e _ => one (F e) G i d e u n)

end LiteralLength
#print axioms LiteralLength.width
#print axioms LiteralLength.capacity
