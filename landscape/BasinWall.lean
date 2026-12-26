/-
SPDX-License-Identifier: MIT
从顶端已复原的盘出发，在整个行程中保持总估价低于起始值加 m−1，
空格便无法触及第 m+1 行。每个不同的可达盘都有更高的估价值。
-/
import BasinFlux
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1000000
variable {n m k cap : Nat} {x y z : Normal n}

inductive Under (n cap : Nat) (x : Normal n) : Nat → Normal n → Prop where
  | start (cheap : score n x<cap) : Under n cap x 0 x
  | step {k : Nat} {y z : Normal n} (prev : Under n cap x k y)
      (edge : RealEdge n y z) (cheap : score n z<cap) : Under n cap x (k+1) z

theorem Under.path (p : Under n cap x k y) : Walk (RealEdge n) x k y := by
  induction p with
  | start => exact .root
  | step _ e _ ih => exact .snoc ih e

theorem Under.last (p : Under n cap x k y) : score n y<cap := by
  cases p with
  | start h => exact h
  | step _ _ h => exact h

def confined (n m : Nat) (x y : Normal n) :=
  ∀ i, y.1 i=x.1 i ∨ (x.1 i).1≤m ∧ (y.1 i).1≤m

theorem unchanged (a : topClear n m x) (b : topClear n m y)
    (c : confined n m x y) : y=x := by
  refine Prod.ext ?_ (b.1.trans a.1.symm)
  funext i
  rcases c i with e|⟨first,last⟩
  · exact e
  rw [a.2 _ (by omega),b.2 _ (by omega)]

theorem account (a : topClear n m x) (c : confined n m x y) :
    score n y=score n x+displacement n x y := by
  have identity : weight (rowGoal n) y = fun i => weight (rowGoal n) x i+weight x y i := by
    funext i
    unfold weight
    rcases c i with e|⟨first,_⟩
    · rw [e]
      simp [md]
    rw [a.2 _ (by omega)]
    simp [md]
  rw [score,manhattan,identity,total_add]
  rfl

theorem confined_step (prev : confined n m x y)
    (lo : y.2.1≤m) (hi : z.2.1≤m) (e : RealEdge n y z) : confined n m x z := by
  intro i
  rw [e.2.2.2.1]
  by_cases moves : y.1 i=z.2
  · have bound : (x.1 i).1≤m := by
      rcases prev i with same|inside
      · rw [←same,moves]
        exact hi
      exact inside.1
    exact Or.inr ⟨bound,by simp [scatter,moves,lo]⟩
  simpa [scatter,moves] using prev i


def ceiling (n m : Nat) (x : Normal n) := score n x+(m-1)

theorem stays (ok : Filled n x) (a : topClear n m x)
    (p : Under n (ceiling n m x) x k y) : confined n m x y := by
  induction p with
  | start => exact fun i => .inl rfl
  | @step k y z p e _ ih =>
    have bound := p.last
    have blank := blank_cost ok a.1 p.path
    have old := account a ih
    rw [a.1] at blank
    simp only [md] at blank
    unfold ceiling at bound
    have near := e.2.2.1
    unfold Adj at near
    exact confined_step ih (by omega) (by omega) e

theorem strictly_higher (ok : Filled n x) (a : topClear n m x)
    (p : Under n (ceiling n m x) x k y) (diff : y≠x) : score n x<score n y := by
  have total := account a (stays ok a p)
  have nonzero : displacement n x y ≠ 0 :=
    fun eq => diff (zero_move ok (proper_end ok.1 p.path) eq)
  omega

theorem local_min (large : 3≤m) (ok : Filled n x) (a : topClear n m x) (e : RealEdge n x y) :
    score n y=score n x+1 := by
  have high := score_step (edge_rev e)
  have under : Under n (ceiling n m x) x 1 y :=
    .step (.start (by unfold ceiling; omega)) e (by unfold ceiling; omega)
  have diff : y≠x := by
    intro eq
    have h := e.2.2.1
    rw [eq] at h
    unfold Adj at h
    omega
  have := strictly_higher ok a under diff
  omega

-- 这是关于整条行程的结论。一旦有盘达到阈值，把原行程拆在该盘。
theorem split_at_high (cap : Nat) (p : Walk (RealEdge n) x k y) :
    Under n cap x k y ∨ ∃ u i j, Walk (RealEdge n) x i u ∧ Walk (RealEdge n) u j y ∧
      i+j=k ∧ cap≤score n u := by
  induction p with
  | root =>
    by_cases low : score n x<cap
    · exact .inl (.start low)
    exact .inr ⟨x,0,0,.root,.root,rfl,by omega⟩
  | @snoc i v y p e ih =>
    rcases ih with cheap|⟨u,r,s,pre,post,len,high⟩
    · by_cases low : score n y<cap
      · exact .inl (.step cheap e low)
      exact .inr ⟨y,i+1,0,.snoc p e,.root,rfl,by omega⟩
    exact .inr ⟨u,r,s+1,pre,.snoc post e,by omega,high⟩


theorem Under.prepend (p : Under n cap x k y) (e : RealEdge n z x)
    (lo : score n z<cap) : Under n cap z (k+1) y := by
  induction p with
  | start h => exact .step (.start lo) e h
  | step _ f h ih => exact .step ih f h

theorem Under.reverse (p : Under n cap x k y) : Under n cap y k x := by
  induction p with
  | start h => exact .start h
  | step _ e lo ih => exact ih.prepend (edge_rev e) lo

theorem escape (ok : Filled n x) (a : topClear n m x) (gain : score n y<score n x) :
    (∀ k, ¬Under n (ceiling n m x) x k y) ∧
    (∀ k, Walk (RealEdge n) x k y → 2*(m-1)+score n x≤k+score n y) := by
  have wall : ∀ k, ¬Under n (ceiling n m x) x k y := by
    intro k p
    have := account a (stays ok a p)
    omega
  refine ⟨wall,?_⟩
  intro len p
  obtain ⟨v,i,j,pre,post,eq,high⟩ := (split_at_high (ceiling n m x) p).resolve_left (wall len)
  have l := md_walk (clean_labels n) (complete_labels n) (reverse_path pre) (rowGoal n)
  have r := md_walk (clean_labels n) (complete_labels n) post (rowGoal n)
  unfold ceiling at high
  unfold score at *
  omega

theorem separate (ox : Filled n x) (oy : Filled n y) (a : topClear n m x)
    (b : topClear n m y) (diff : x≠y) :
    (∀ k, ¬Under n (max (score n x) (score n y)+(m-1)) x k y) ∧
    (∀ k, Walk (RealEdge n) x k y →
      2*(m-1)+2*max (score n x) (score n y) ≤ k+score n x+score n y) := by
  let cap := max (score n x) (score n y)+(m-1)
  have wall : ∀ k, ¬Under n cap x k y := by
    intro k p
    dsimp only [cap] at p
    by_cases le : score n x≤score n y
    · rw [Nat.max_eq_right le] at p
      exact diff (unchanged b a (stays oy b p.reverse))
    rw [Nat.max_eq_left (by omega)] at p
    exact diff (unchanged a b (stays ox a p)).symm
  refine ⟨wall,?_⟩
  intro len p
  obtain ⟨v,i,j,pre,post,eq,high⟩ := (split_at_high cap p).resolve_left (wall len)
  have l := md_walk (clean_labels n) (complete_labels n) (reverse_path pre) (rowGoal n)
  have r := md_walk (clean_labels n) (complete_labels n) post (rowGoal n)
  dsimp only [cap] at high
  unfold score at *
  omega

#print axioms local_min
#print axioms escape
#print axioms separate
end Geo.Basin
