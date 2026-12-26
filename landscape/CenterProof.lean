/-
SPDX-License-Identifier: MIT
对任意真解的二次超额。参数 n 是 8 的倍数，p 行的水平费用可改为循环位移。
-/
import CenterPairs
open ClearRows Parking
namespace OptimalSearch.Sliding.Hard
set_option maxHeartbeats 1000000
variable {n p : Nat}

theorem quadratic_slack {m q b w j : Nat} (hn : 65536≤n)
    (eq : 8*q=n) (sub : 2*m≤n*n ∧ n*n≤2*m+2)
    (bad : 4*b≤n*n) (cost : 8*w≤n*n*n) (inv : m*m≤2*j+m+2*(q*b)) :
    (n-1)*(16*w+n*n)≤16*j := by
  have count := Nat.mul_le_mul sub.2 sub.2
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc 2,Nat.mul_left_comm m 2] at count
  have except := Nat.mul_le_mul (Nat.le_of_eq eq) bad
  rw [Nat.mul_assoc 8,Nat.mul_left_comm q 4,←Nat.mul_assoc n] at except
  have upper := Nat.mul_le_mul_left (n-1)
    (show 16*w+n*n≤2*(n*n*n)+n*n by omega)
  have expand := congrArg (fun z => z*(2*(n*n*n)+n*n))
    (show n-1+1=n by omega)
  dsimp only at expand
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add n,Nat.mul_left_comm n 2,
      ←Nat.mul_assoc n (n*n),←Nat.mul_assoc n n n] at expand
  have slope := Nat.mul_le_mul_left (n*n) hn
  rw [Nat.mul_comm _ 65536] at slope
  have pos := Nat.mul_le_mul (show 1≤n by omega) (show 1≤n by omega)
  rw [←Nat.mul_assoc (n*n) n n] at count
  omega

theorem initial_extra (h : Size n p) :
    (n-1)*(16*total ((core n).map (mdV (start n) (goal n p)))+n*n) ≤
      16*inversions n (core n) (goal n p) true (start n) := by
  have eq := h.mult
  have count := pair_count h (l:=core n) (filt_distinct _ (labels_distinct n)) (fun _ mem => mem)
  have extra := quadratic_slack h.large (show 8*(n/8)=n by omega) (central_count h)
    (central_quarter h) (central_cost h) count
  unfold inversions
  exact Nat.le_trans extra (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))

def initialMD (n p : Nat) :=
  total ((labels n).map (mdV (start n) (goal n p))) +
  total ((labels n).map (mdH (start n) (goal n p)))

theorem true_cost (h : Size n p) {k : Nat}
    (path : Walk (RealEdge n) (start n) k (goal n p)) :
    16*initialMD n p + n*n ≤ 16*k := by
  have hn := h.large
  exact central_lower (by omega) (labels_distinct n) (center n) path (initial_extra h)

#print axioms quadratic_slack
#print axioms initial_extra
#print axioms true_cost
end OptimalSearch.Sliding.Hard
