-- SPDX-License-Identifier: MIT
-- 从标准目标出发，以成对换位构造所有方块都到达中心对称位置的可解局面。
import models.HalfTurn
namespace SizeFloor
open SlideCore Freight SharedLine SharedGrid

variable {n i j : Nat} {A : Board}

-- 按行编号。中心对称的两个格子的编号之和为 n² − 1。
private def back (n i : Nat) := n*n-1-i

private theorem opp (hi : i < n*n) :
    square n (back n i) = spin n (square n i) := by
  have hr : i/n < n := (square_inside hi).1
  have hc : i%n < n := (square_inside hi).2
  have k := bmake i n
  have eq : n-1-i/n + i/n + 1 = n := by omega
  have m := congrArg (fun a => a*n) eq
  simp only [Nat.add_mul,Nat.one_mul] at m
  have f : back n i = block n (n-1-i/n) (n-1-i%n) := by
    unfold block at k
    unfold back block
    omega
  have b : n-1-i%n < n := by omega
  rw [f]
  simp only [square, spin, bdiv b, bmod b]

private theorem zeroSquare (n : Nat) : square n 0 = origin := by
  simp [square,origin]

private theorem lastSquare (h : 0 < n*n) : square n (back n 0) = corner n := by
  rw [opp h, zeroSquare, spin_zero]

private theorem apart (hi : i < n*n) (hj : j < n*n) (h : i ≠ j) :
    square n i ≠ square n j :=
  fun e => h (square_sep n i j hi hj e)

-- 恰好互换了前 k 个格子与从末尾数的 k 个格子，其余不动。
private def Done (n k : Nat) (A : Board) : Prop :=
  ∀ i, i < n*n → A (square n i) =
    if i < k ∨ back n i < k then square n (back n i) else square n i

private theorem start (n : Nat) : Done n 0 id := by
  intro j _
  rw [if_neg (by omega)]
  rfl

private theorem insert (hi : i+i+1 < n*n) (h : Done n i A) :
    Done n (i+1) (swap (square n i) (square n (back n i)) A) := by
  intro j hj
  have ri : i < back n i := by unfold back; omega
  have bi : back n i < n*n := by unfold back; omega
  have ii : back n (back n i) = i := by unfold back; omega
  by_cases e : j=i
  · subst j
    rw [Lane.sw_left,h _ bi,ii,if_neg (by omega),if_pos (by omega)]
  by_cases d : j=back n i
  · subst j
    rw [Lane.sw_right,h _ (by omega),ii,if_neg (by omega),if_pos (by omega)]
  rw [Lane.sw_away _ (apart hj (by omega) e) (apart hj bi d),h j hj]
  have ne : back n j ≠ i := by unfold back at *; omega
  split <;> split <;> first | rfl | omega

-- 第一次同时交换两组格子。其中第一组是空格所在的两个对角。
private theorem beginPairs (hn : 5 ≤ n) :
    ∃ B, SlideCore.Solvable n B origin ∧ Done n 2 B := by
  have nn : 25 ≤ n*n := Nat.mul_le_mul hn hn
  have h₀ : 0 < n*n := by omega
  have h₁ : 1 < n*n := by omega
  have b₀ : back n 0 < n*n := by unfold back; omega
  have b₁ : back n 1 < n*n := by unfold back; omega
  have jmp := local_transport.1 id (Finishing.whole hn)
    (Finishing.here (square_inside b₀)) (Finishing.here (square_inside h₀))
    (Finishing.here (square_inside h₁)) (Finishing.here (square_inside b₁))
    (apart b₀ h₀ (by unfold back; omega))
    (apart b₀ h₁ (by unfold back; omega))
    (apart b₀ b₁ (by unfold back; omega))
    (apart h₀ h₁ (by omega))
    (apart h₀ b₁ (by unfold back; omega))
    (apart h₁ b₁ (by unfold back; omega))
  have same : sameColor (square n (back n 0)) (square n 0) := by
    rw [lastSquare h₀, zeroSquare]
    simp only [sameColor,dist,corner,origin]
    omega
  unfold jump at jmp
  rw [if_pos same,swap_comm (square n (back n 0)) (square n 0)] at jmp
  have s := jmp.reverse
  have t := insert (i:=1) (by omega) (insert (i:=0) (by omega) (start n))
  refine ⟨_,⟨2992*(n+n),?_⟩,t⟩
  simpa only [lastSquare h₀,zeroSquare] using s

-- 此后的双换位避开左上角的空格，各组结束后空格回到原位。
private theorem morePairs (hn : 5 ≤ n) (lo : 0 < i) (hi : i+i+3 < n*n)
    (s : SlideCore.Solvable n A origin) (h : Done n i A) :
    ∃ B, SlideCore.Solvable n B origin ∧ Done n (i+2) B := by
  obtain ⟨k, run⟩ := s
  have b₀ : 0 < back n i ∧ back n i < n*n := by unfold back; omega
  have b₁ : 0 < back n (i+1) ∧ back n (i+1) < n*n := by unfold back; omega
  have hi₀ : i < n*n := by omega
  have hi₁ : i+1 < n*n := by omega
  have avoid (j : Nat) (hj : j < n*n) (pj : 0 < j) : origin ≠ square n j := by
    rw [← zeroSquare n]
    exact apart (by omega) hj (by omega)
  have mov := local_transport.2 A (Finishing.whole hn) (Finishing.here run.src)
    (Finishing.here (square_inside hi₀)) (Finishing.here (square_inside b₀.2))
    (Finishing.here (square_inside hi₁)) (Finishing.here (square_inside b₁.2))
    (avoid _ hi₀ lo) (avoid _ b₀.2 b₀.1) (avoid _ hi₁ (by omega))
    (avoid _ b₁.2 b₁.1) (apart hi₀ b₀.2 (by unfold back; omega))
    (apart hi₁ b₁.2 (by unfold back; omega))
  exact ⟨_,⟨_,mov.reverse.trans run⟩,insert (by omega) (insert (by omega) h)⟩

private theorem build (hn : 5 ≤ n) (k : Nat) (fits : 4*(k+1) ≤ n*n) :
    ∃ B, SlideCore.Solvable n B origin ∧ Done n (2*(k+1)) B := by
  induction k with
  | zero => exact beginPairs hn
  | succ k ih =>
    obtain ⟨A,s,h⟩ := ih (by omega)
    rw [show 2*(k+1+1) = 2*(k+1)+2 by omega]
    exact morePairs hn (by omega) (by omega) s h

-- 平方数模四只能余零或一。因此每次做两个换位，最后至多留下中心格。
private theorem residue (n : Nat) : n*n%4 ≤ 1 := by
  rw [Nat.mul_mod]
  have h : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases h with e|e|e|e <;> rw [e] <;> decide

private theorem full (hn : 5 ≤ n) :
    ∃ A : SlideCore.Board, SlideCore.Solvable n A origin ∧
      ∀ p : Cell, inside n p → A p = spin n p := by
  have nn : 25 ≤ n*n := Nat.mul_le_mul hn hn
  have m := residue n
  let k := n*n/4 - 1
  have f : 4*(k+1) ≤ n*n := by dsimp [k]; omega
  have g : n*n ≤ 4*(k+1)+1 := by dsimp [k]; omega
  obtain ⟨B,s,h⟩ := build hn k f
  refine ⟨B,s,?_⟩
  intro p hp
  obtain ⟨j,hj,rfl⟩ := square_hit hp
  rw [h j hj,← opp hj]
  split
  · rfl
  · congr 1
    unfold back at *
    omega

-- 小尺寸直接给出从目标出发的空格轨迹。每项记下一格的行优先编号。
-- 检查相邻性和边界后，同时核对所有终点坐标。这里只需可达，不要求最短。
private def play (n : Nat) (B : Board) (s : Cell) : List Nat → Board
  | [] => B
  | i::is => play n (swap s (square n i) B) (square n i) is

private def valid (n : Nat) (s : Cell) : List Nat → Bool
  | [] => decide (s = origin)
  | i::is => decide (i < n*n ∧ dist s (square n i) = 1) && valid n (square n i) is

private theorem legal (B : Board) (s : Cell) (xs : List Nat)
    (hs : inside n s) (ok : valid n s xs = true) :
    Run n B (play n B s xs) s origin xs.length := by
  induction xs generalizing B s with
  | nil =>
    have h : s = origin := of_decide_eq_true ok
    subst s
    exact .stop hs
  | cons i is ih =>
    rw [valid,Bool.and_eq_true] at ok
    obtain ⟨h,m⟩ := of_decide_eq_true ok.1
    exact .step hs (square_inside h) m (ih _ _ (square_inside h) ok.2)

private def agree (n : Nat) (B : Board) : Nat → Bool
  | 0 => true
  | j+1 => decide (B (square n j) = spin n (square n j)) && agree n B j

private theorem agreed (m : Nat) (h : agree n A m = true) :
    ∀ j, j < m → A (square n j) = spin n (square n j) := by
  induction m with
  | zero => intro j hj; omega
  | succ t ih =>
    rw [agree,Bool.and_eq_true] at h
    intro j hj
    by_cases e : j=t
    · subst j; exact of_decide_eq_true h.1
    exact ih h.2 j (by omega)

private theorem small (n : Nat) (xs : List Nat)
    (hc : (corner n).1 < n ∧ (corner n).2 < n)
    (h : valid n (corner n) xs = true)
    (g : agree n (play n id (corner n) xs) (n*n) = true) :
    ∃ A : SlideCore.Board, SlideCore.Solvable n A origin ∧
      ∀ p : Cell, inside n p → A p = spin n p := by
  refine ⟨_,⟨_,(legal id (corner n) xs hc h).reverse⟩,?_⟩
  intro p hp
  obtain ⟨j,hj,rfl⟩ := square_hit hp
  exact agreed _ g j hj

private def route3 : List Nat :=
  [5,2,1,0,3,4,1,2,5,4,7,8,5,2,1,4,5,2,1,0,3,6,
   7,4,5,2,1,0,3,6,7,4,1,0,3,4,5,2,1,4,3,0]

private def route4 : List Nat :=
  [11,7,3,2,1,0,4,5,1,2,6,5,9,10,6,7,11,10,14,15,11,7,
   6,5,1,0,4,8,9,5,6,10,9,13,14,10,6,7,3,2,1,5,6,7,
   11,10,9,5,4,8,12,13,9,5,6,10,9,5,4,8,12,13,9,5,6,2,
   3,7,6,10,11,7,3,2,1,0,4,5,1,2,6,5,9,10,6,7,3,2,
   1,5,6,7,3,2,1,0,4,8,9,5,6,2,1,0,4,8,9,5,1,2,
   3,7,6,2,1,5,6,7,3,2,1,0,4,5,6,2,1,5,4,0,1,2,
   6,5,1,0,4,5,1,0]

set_option maxRecDepth 8192 in
theorem reach {n : Nat} (hn : 3 ≤ n) :
    ∃ A : SlideCore.Board, SlideCore.Solvable n A Freight.origin ∧
      ∀ p : SlideCore.Cell, SlideCore.inside n p → A p = Freight.spin n p := by
  by_cases three : n = 3
  · subst n
    exact small 3 route3 (by decide) (by decide) (by decide)
  by_cases four : n = 4
  · subst n
    exact small 4 route4 (by decide) (by decide) (by decide)
  exact full (by omega)

#print axioms reach
end SizeFloor
