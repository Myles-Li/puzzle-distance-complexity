-- SPDX-License-Identifier: MIT
-- 逐格填写候选盘。分数由总补全数扣去失败项之和，负值截为零。
import SteerRate
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n r i j z : Nat} {A B X : Board} {f : Board → Nat}

-- 在 0 到 r 的闭区间上取最早达到最大值的位置。
def best (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r+1 => if a (best a r)<a (r+1) then r+1 else best a r

theorem best_lt (a : Nat → Nat) (r : Nat) : best a r<r+1 := by
  induction r with
  | zero => simp [best]
  | succ r ih => rw [best]; split <;> omega

theorem best_ge (a : Nat → Nat) (h : i<r+1) : a i≤a (best a r) := by
  induction r with
  | zero => rw [best,show i=0 by omega]; exact Nat.le_refl _
  | succ r ih =>
    by_cases e : i=r+1
    · subst i;rw [best];split <;> omega
    have := ih (by omega)
    rw [best];split <;> omega

def score (n : Nat) (f : Board → Nat) (r : Nat) (B : Board) :=
  mass r - mix n f r B

def row (n : Nat) (f : Board → Nat) (r : Nat) (B : Board) (i : Nat) :=
  score n f r (take n r i B)

theorem flow (n : Nat) (f : Board → Nat) (r : Nat) (B : Board) :
    score n f (r+1) B ≤ total (r+1) (row n f r B) := by
  let v := fun i => mix n f r (take n r i B)
  have t : (r+1)*mass r≤ total (r+1) (row n f r B)+total (r+1) v := by
    rw [←total_const,←total_add]
    exact total_mono _ (fun i _ => by dsimp [row,score,v];omega)
  change (r+1)*mass r - total (r+1) v ≤ _
  omega

def peak (a : Nat → Nat) (r : Nat) := a (best a r)
def next (a : Nat → Nat) (z r i : Nat) :=
  if alter z (peak a r) (a i) then best a r else i

def fee (a : Nat → Nat) (z r i : Nat) :=
  if alter z (peak a r) (a i) then 1 else 0

theorem next_lt (a : Nat → Nat) (z : Nat) (hi : i<r+1) : next a z r i<r+1 := by
  rw [next];split
  · exact best_lt a r
  exact hi

theorem next_val (a : Nat → Nat) (z r i : Nat) :
    a (next a z r i)=keep z (peak a r) (a i) := by
  rw [next,keep];split <;> rfl

theorem peak_pos (p : 0<score n f (r+1) B) : 0<peak (row n f r B) r := by
  have a := flow n f r B
  have b : total (r+1) (row n f r B)≤(r+1)*peak (row n f r B) r := by
    rw [←total_const];exact total_mono _ (fun _ hi => best_ge _ hi)
  by_cases h : peak (row n f r B) r=0
  · rw [h,Nat.mul_zero] at b;omega
  omega

theorem step_pos (p : 0<score n f (r+1) B) (hz : 0<z) (i : Nat) :
    0<score n f r (take n r (next (row n f r B) z r i) B) := by
  change 0<row n f r B _
  rw [next_val (row n f r B)]
  exact positive hz (peak_pos p) _

-- 求输入盘在无修改的 Fisher-Yates 编码中的当前下标。
def lookup (n r : Nat) (A X : Board) :=
  best (fun i => if A (Freight.square n i)=X (Freight.square n r) then 1 else 0) r

theorem lookup_ok (a : Regular n A) (x : Regular n X) (e : agree n (r+1) A X)
    (h : r<n*n) :
    lookup n r A X<r+1 ∧ A (Freight.square n (lookup n r A X))=X (Freight.square n r) := by
  obtain ⟨i,hi,v⟩ := prefix_target x a (fun _ hj hk => (e _ hj hk).symm) h
    (Nat.lt_succ_self r)
  let g := fun i => if A (Freight.square n i)=X (Freight.square n r) then 1 else 0
  have q := best_ge g hi
  have u : g i = 1 := if_pos v.symm
  rw [u] at q
  refine ⟨best_lt g r,?_⟩
  change A (Freight.square n (best g r))=X (Freight.square n r)
  by_cases ok : A (Freight.square n (best g r))=X (Freight.square n r)
  · exact ok
  have d : g (best g r) = 0 := if_neg ok
  omega

theorem lookup_eq (a : Regular n A) (x : Regular n X) (h : r<n*n)
    (hi : i<r+1) (e : agree n r (take n r i A) X) : lookup n r A X=i := by
  have u : agree n (r+1) A X := by
    intro j j0 j1
    have b : Freight.square n j ≠ Freight.square n r := fun t => by
      have := square_sep _ _ _ j1 h t;omega
    have c : Freight.square n j ≠ Freight.square n i := fun t => by
      have := square_sep _ _ _ j1 (by omega : i<n*n) t;omega
    simpa [take,swap,exchange,b,c] using e j (by omega) j1
  obtain ⟨k,v⟩ := lookup_ok a x u h
  have w : A (Freight.square n i)=X (Freight.square n r) := by
    simpa [take,swap,exchange] using e r (Nat.le_refl _) h
  exact square_sep _ _ _ (by omega) (by omega) (a.inj (v.trans w.symm))

def plan (n z : Nat) (f : Board → Nat) : Nat → Board → Board → Board → Nat × Board
  | 0,_,B,_ => (0,B)
  | r+1,A,B,X =>
    let i := lookup n r A X
    let a := row n f r B
    let t := plan n z f r (take n r i A) (take n r (next a z r i) B) X
    (fee a z r i+t.1, t.2)

theorem plan_step (a : Regular n A) (x : Regular n X) (h : r<n*n)
    (hi : i<r+1) (e : agree n r (take n r i A) X) (B : Board) (z : Nat) (f : Board → Nat) :
    plan n z f (r+1) A B X=
      let v := row n f r B
      let t := plan n z f r (take n r i A) (take n r (next v z r i) B) X
      (fee v z r i+t.1,t.2) := by
  rw [plan,lookup_eq a x h hi e]

theorem cap (n z : Nat) (f : Board → Nat) (r : Nat) (A B X : Board) :
    (plan n z f r A B X).1 ≤ r := by
  induction r generalizing A B with
  | zero => simp [plan]
  | succ r ih =>
    let i := lookup n r A X
    let a := row n f r B
    have t := ih (take n r i A) (take n r (next a z r i) B)
    change fee a z r i+(plan n z f r (take n r i A) (take n r (next a z r i) B) X).1≤r+1
    have : fee a z r i≤1 := by unfold fee; split <;> omega
    omega

#print axioms flow
#print axioms step_pos
#print axioms lookup_eq
#print axioms cap
end BoardSpread.Steer

