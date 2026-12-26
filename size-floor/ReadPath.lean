-- SPDX-License-Identifier: MIT
-- 从真实滑步轨迹得到两种读序的轨迹。Run 给的是预算，实际步数允许更短。
import ReadStep
import models.HalfTurn
namespace SizeFloor
open SlideCore PatternSearch
variable {n k t : Nat} {A B : Board} {a b : Cell}

private theorem prepend {x y z : PairRead} (e : Step k x y) (w : Walk (Step k) y t z) :
    Walk (Step k) x (t+1) z := by
  induction w with
  | zero => exact .push .zero e
  | push _ p ih => exact .push ih p

theorem project (r : Run n A B a b k) :
    ∃ m, m ≤ k ∧ Walk (Step (n-1)) (readings n A a) m (readings n B b) := by
  induction r with
  | stop _ => exact ⟨0, Nat.zero_le _, .zero⟩
  | step hs hu h _ ih =>
      obtain ⟨m,hk,w⟩ := ih
      exact ⟨m+1, Nat.succ_le_succ hk, prepend (readStep _ hs hu h) w⟩

private theorem idnum (n : Nat) (c : Bool) (i : Nat) :
    code n c (cellAt n c i) = i := by
  have h := Nat.div_add_mod i n
  rw [Nat.mul_comm n (i/n)] at h
  cases c <;> exact h

-- 目标的末格为空格，各读序恰为 0,…,n²-2。
private theorem increasing (c : Bool) (i m : Nat) :
    seqFrom (labels n c id) i m = asc i m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
      have val : labels n c id i = i := idnum n c i
      rw [seqFrom, val, ih, asc]

theorem readGoal (hn : 0 < n) (c : Bool) :
    reading n c id (corner n) = asc 0 (n*n-1) := by
  have idx : code n c (corner n) = n*n-1 := by
    have mul : (n-1)*n+n=n*n := by
      rw [← Nat.succ_mul, show (n-1).succ=n by omega]
    have ge : n ≤ n*n := Nat.le_mul_of_pos_right n hn
    cases c <;> change (n-1)*n+(n-1) = n*n-1 <;> omega
  unfold reading dropBlank
  rw [idx, Nat.sub_self, seqFrom, List.append_nil, increasing]

-- 旋转一百八十度使每一对数字块在两种读序中都反过来。
private theorem flipped {p : Cell} (c : Bool) (hp : inside n p) :
    code n c (Freight.spin n p) + code n c p + 1 = n*n := by
  have axis {x y : Nat} (hx : x<n) (hy : y<n) :
      (n-1-x)*n + (n-1-y) + (x*n+y) + 1 = n*n := by
    have e := congrArg (fun j => j*n) (show n-1-x+x+1=n by omega)
    simp only [Nat.add_mul, Nat.one_mul] at e
    omega
  cases c
  · exact axis hp.1 hp.2
  · exact axis hp.2 hp.1

private theorem decreasing (c : Bool) (spin : ∀ p, inside n p → A p = Freight.spin n p)
    (m i : Nat) (endAt : i + m = n*n) :
    seqFrom (labels n c A) i m = rev m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
      have hi : i < n*n := by omega
      have pos : inside n (cellAt n c i) := by
        have a := Freight.square_inside hi
        cases c
        · exact a
        · exact ⟨a.2,a.1⟩
      have val : labels n c A i = m := by
        have e := flipped c pos
        rw [idnum] at e
        rw [labels,spin _ pos]
        omega
      rw [seqFrom,val,ih (i+1) (by omega),rev]

theorem readHalf (hn : 0 < n) (c : Bool) (spin : ∀ p, inside n p → A p = Freight.spin n p) :
    reading n c A Freight.origin = rev (n*n-1) := by
  have idx : code n c Freight.origin = 0 := by simp [code,Freight.origin]
  have p := Nat.mul_pos hn hn
  unfold reading dropBlank
  rw [idx, Nat.sub_zero, seqFrom, List.nil_append, decreasing c spin _ _ (by omega)]

-- 以逆序对总量除以每步最多跨越的 n-1 对。此处不假定给出的是最短解。
theorem halfFloor (hn : 2 ≤ n) (spin : ∀ p, inside n p → A p = Freight.spin n p)
    (r : Run n A id Freight.origin (corner n) k) :
    n^3+n^2 ≤ k+2*n+2 := by
  obtain ⟨m,hm,w⟩ := project r
  have pos : 0<n := by omega
  unfold readings at w
  rw [readHalf pos false spin,readHalf pos true spin,readGoal pos,readGoal pos] at w
  have mul : (n-1)*n+n=n*n := by
    rw [← Nat.succ_mul, show (n-1).succ=n by omega]
  have ge : n ≤ n*n := Nat.le_mul_of_pos_right n pos
  have eq : (n-1)*(n-1+2)=n*n-1 := by
    rw [show n-1+2=n+1 by omega,Nat.mul_succ]
    omega
  rw [← eq] at w
  have cost := reverse_cost w (by omega)
  rw [eq,show n-1+2=n+1 by omega,Nat.add_mul,Nat.one_mul] at cost
  have lift : n*(n*n-1-1)+2*n=n*n*n := by
    rw [Nat.mul_comm 2 n, ← Nat.mul_add, show n*n-1-1+2=n*n by omega, ← Nat.mul_assoc]
  rw [Nat.pow_succ, Nat.pow_two]
  omega

#print axioms project
#print axioms halfFloor
end SizeFloor
