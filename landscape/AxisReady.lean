/-
SPDX-License-Identifier: MIT
当 128g≤n³ 时，任意 g 步前缀的两个整盘逆序界均低于相应轴的曼哈顿和。
-/
import InitialPairs
import CenterProof
open ClearRows Parking
namespace OptimalSearch.Sliding.Hard
variable {n p g : Nat}

theorem axis_slack {m j : Nat} (hn : 65536≤n)
    (dist : 511*(n*n*n)-1024*n ≤ 1024*m) (inv : 50*j≤24*(n*n*n*n))
    (len : 128*g≤n*n*n) : j+2*((n-1)*g)≤(n-1)*m := by
  have md := Nat.mul_le_mul_left (n-1)
    (show 511*(n*n*n)≤1024*m+1024*n by omega)
  rw [Nat.mul_left_comm _ 511,Nat.mul_add,Nat.mul_left_comm _ 1024,
      Nat.mul_left_comm (n-1) 1024 n] at md
  have loss := Nat.mul_le_mul_right n (show n-1≤n by omega)
  have bend := congrArg (fun z => z*(n*n*n)) (show n-1+1=n by omega)
  dsimp only at bend
  rw [Nat.add_mul,Nat.one_mul,←Nat.mul_assoc n (n*n),←Nat.mul_assoc n n n] at bend
  have gg := Nat.mul_le_mul (show n-1≤n by omega) len
  rw [Nat.mul_left_comm _ 128,←Nat.mul_assoc n (n*n),←Nat.mul_assoc n n n] at gg
  have a := Nat.mul_le_mul_left (n*n) hn
  have b := Nat.mul_le_mul_left (n*n*n) hn
  rw [Nat.mul_comm _ 65536] at a b
  omega

theorem start_ready (h : Size n p) (len : 128*g≤n*n*n) (v : Bool) :
    inversions n (labels n) (goal n p) v (start n)+2*((n-1)*g) ≤
      (n-1)*total ((labels n).map (axis v (start n) (goal n p))) :=
  axis_slack h.large (initial_axis_floor h v) (low_inverse h v) len

theorem prefix_ready (h : Size n p) {x : Box (Tile n)}
    (path : Walk (RealEdge n) (start n) g x) (len : 128*g≤n*n*n) :
    inversions n (labels n) (goal n p) true x ≤
      (n-1)*total ((labels n).map (mdV x (goal n p))) ∧
    inversions n (labels n) (goal n p) false x ≤
      (n-1)*total ((labels n).map (mdH x (goal n p))) :=
  axes_from_start n (labels n) (labels_distinct n) (start n) x (goal n p) path
    (inversions n (labels n) (goal n p)) (n-1)
    (support_inversions n (labels_distinct n) (goal n p)) (start_ready h len true)
    (start_ready h len false)

#print axioms start_ready
#print axioms prefix_ready
end OptimalSearch.Sliding.Hard
