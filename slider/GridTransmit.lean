-- SPDX-License-Identifier: MIT
import GridComponents

/-!
奇偶矩阵是线性映射。每个非零差向量恰有每个首输入的一份贡献，
故原总权界还可省去一个 2^m，最小距离严格大于 6m。
-/
namespace Grid.Dense
open PuzzleLogic SwitchCost Valley
variable {m n : Nat}

theorem linear (a x y : Bits m) : parity m a (vx x y) = bx (parity m a x) (parity m a y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have tail_eq : tail (vx x y) = vx (tail x) (tail y) := rfl
    simp only [parity,tail_eq,ih]
    change bx (a 0 && bx (x 0) (y 0)) _ = _
    cases a 0 <;> cases x 0 <;> cases y 0 <;>
      cases parity m (tail a) (tail x) <;> cases parity m (tail a) (tail y) <;> decide

theorem dist_invariant (c : Matrix m n) (r x y : Bits m) :
    distance (enc c (vx r x)) (enc c (vx r y)) = distance (enc c x) (enc c y) := by
  have same : miss (enc c (vx r x)) (enc c (vx r y)) = miss (enc c x) (enc c y) := by
    funext i
    simp only [miss,enc,linear]
    cases parity m (c i) r <;> cases parity m (c i) x <;> cases parity m (c i) y <;> rfl
  simp only [distance,same]

theorem sum_pairs (c : Matrix m n) :
    energy c = sum (fun x => sum (fun y => weight c (x,y)) (words m)) (words m) := by
  unfold energy pairs
  generalize words m = xs
  suffices ∀ ys : List (Bits m), sum (weight c) (ys.bind (fun x => xs.map (fun y => (x,y)))) =
      sum (fun x => sum (fun y => weight c (x,y)) xs) ys from this xs
  intro ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change sum (weight c) (xs.map (fun v => (y,v)) ++
      ys.bind (fun x => xs.map (fun v => (x,v)))) = _
    rw [sum_cat,sum_map,ih,sum]

theorem boost (c : Matrix m n) (x y : Bits m) (ne : x ≠ y) :
    2^m * 2^(n-distance (enc c x) (enc c y)) ≤ energy c := by
  rw [sum_pairs,Nat.mul_comm,←words_size m,←sum_const]
  apply sum_bound
  intro u
  let r := vx u x
  have ux : vx r x = u := by rw [interchange]; exact (shifted _ _ _).mpr rfl
  have u_ne : distance u (vx r y) ≠ 0 := by
    intro eq
    exact ne (vx_one r _ _ (ux.trans (ham_zero.mp eq)))
  have step := dist_invariant c r x y
  rw [ux] at step
  have low := bounded_by_sum (words m) (fun v => weight c (u,v))
    (((words_list _).2 (vx r y)).mpr trivial)
  simpa only [weight,if_neg u_ne,step] using low

theorem spread (c : Matrix m (length m)) (low : energy c < 2^(13*m))
    {x y : Bits m} (ne : x ≠ y) : 6*m < distance (enc c x) (enc c y) := by
  apply Nat.lt_of_not_le
  intro near
  have high := boost c x y ne
  rw [← Nat.pow_add] at high
  have exp : 13*m ≤ m + (length m-distance (enc c x) (enc c y)) := by
    unfold length
    omega
  exact (Nat.not_le.mpr low) (Nat.le_trans (Nat.pow_le_pow_right (by decide : 2>0) exp) high)

#print axioms linear
#print axioms dist_invariant
#print axioms boost
#print axioms spread
end Grid.Dense
