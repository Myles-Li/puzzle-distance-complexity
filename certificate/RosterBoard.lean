-- SPDX-License-Identifier: MIT
-- 单牌表数量下界。坐标是从一开始的（行，列），位移方向按数字牌而非空格计。
import RosterPush
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Roster
open Wind Drift
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n k r m L : Nat} {a b c t p q : XY} {x y : Normal n}

-- 一对行在区间 [j,n] 上各向右循环一格。最后一列的牌只通过相邻交换向左移动。
def half (n : Nat) (r j : Int) (z : XY) : XY :=
  if r≤z.1 ∧ z.1≤r+1 ∧ j≤z.2 ∧ z.2≤n then
    (z.1, if z.2=(n:Int) then j else z.2+1) else z

theorem half_end (n : Nat) (r : Int) : half n r n=id := by
  funext z
  unfold half
  split
  · rename_i h
    have eq : z.2=(n:Int) := by omega
    rw [if_pos eq,←eq]
    rfl
  rfl

theorem half_next {r j : Int} (low : j<(n:Int)) :
    (fun z => pair r j (half n r (j+1) z))=half n r j := by
  funext z
  unfold pair half
  by_cases row : r≤z.1 ∧ z.1≤r+1
  · obtain ⟨x,y⟩ := z
    simp only at row
    simp only [row.1,row.2,true_and]
    split <;> simp only [row.1,row.2,and_self,ite_true,Prod.mk.injEq]
    all_goals repeat' first | omega | split
    all_goals apply Prod.ext <;> simp only <;> omega
  obtain ⟨x,y⟩ := z
  simp only at row
  by_cases a : r≤x
  · simp [show ¬ x≤r+1 by omega]
  simp [a]

theorem two_rows {r : Int} (fit : 1≤r ∧ r+2≤n) :
    Effect n (n,n) (n,n) (half n r 1) := by
  have sweep (w : Nat) (j : Int) (ok : 1≤j ∧ j+w=n) : Effect n (n,n) (n,n) (half n r j) := by
    induction w generalizing j with
    | zero =>
      rw [show j=(n:Int) by omega,half_end]
      exact idle _
    | succ w ih =>
      have prev := ih (j+1) (by omega)
      rw [←half_next (by omega)]
      exact prev.after (remote (by omega))
  exact sweep (n-1) 1 (by omega)

def rotateRows (n k : Nat) (z : XY) : XY :=
  if 1≤z.1 ∧ z.1≤k ∧ 1≤z.2 ∧ z.2≤n then
    (z.1, if z.2=(n:Int) then 1 else z.2+1) else z

theorem pair_rows (n k : Nat) :
    (fun z => half n (k+1) 1 (rotateRows n k z))=rotateRows n (k+2) := by
  funext z
  have row : (rotateRows n k z).1=z.1 := by unfold rotateRows;split <;> rfl
  unfold half
  simp only [row]
  by_cases old : z.1≤k
  · simp [show ¬ (k:Int)+1≤z.1 by omega,rotateRows,old,show z.1≤(k:Int)+2 by omega]
  simp only [rotateRows,old,false_and,and_false,ite_false]
  have eq : ((k:Int)+1≤z.1 ∧ z.1≤(k:Int)+1+1 ∧ 1≤z.2 ∧ z.2≤n) ↔
      (1≤z.1 ∧ z.1≤((k+2:Nat):Int) ∧ 1≤z.2 ∧ z.2≤n) := by omega
  simp only [eq]

theorem rows (s : Nat) (fit : 2*s<n) : Effect n (n,n) (n,n) (rotateRows n (2*s)) := by
  induction s with
  | zero =>
    rw [show rotateRows n (2*0)=id by
      funext z
      unfold rotateRows
      split
      · omega
      rfl]
    exact idle _
  | succ s ih =>
    rw [show 2*(s+1)=2*s+2 by omega,←pair_rows]
    exact (ih (by omega)).after (two_rows (by omega))

def board (n k : Nat) : Normal n := (fun i => rotateRows n k (home i),(n,n))

theorem solvable (s : Nat) (fit : 2*s<n) :
    Filled n (board n (2*s)) ∧ ∃ d, Walk (RealEdge n) (board n (2*s)) d (rowGoal n) := by
  obtain ⟨y,ok,blank,act,d,path⟩ := rows s fit (rowGoal n) (goal_full (by omega)) rfl
  have eq : y=board n (2*s) := Prod.ext (funext act) blank
  rw [←eq]
  exact ⟨ok,d,reverse_path path⟩

#print axioms two_rows
#print axioms rows
#print axioms solvable
end Geo.Roster
