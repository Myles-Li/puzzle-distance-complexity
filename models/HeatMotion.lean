-- SPDX-License-Identifier: MIT
-- 单次未触碰过的位置交换使分值严格增加二。每两次交换合并成真实滑步。
import HeatPair
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Heat
set_option maxHeartbeats 1250000
variable {n k s r : Nat} {f : Nat → Nat}

theorem sample (big : 5≤n) {i : Nat} (a : i<n/2*(n/2)) {e : Nat} (h : e≤1) :
    ∃ j, (rowGoal n).1 j=slot n i e :=
  (goal_full (n:=n) (by omega)).2 _ (in_board big a h) (Ne.symm (no_blank big a e))

theorem score_step (big : 5≤n) (room : r*s≤n/2*(n/2)) (small : ∀ i, f i<s)
    (lim : k<r) :
    score n (board n s f (k+1))=score n (board n s f k)+2 := by
  let m := k*s+f k
  have spot : m<n/2*(n/2) := fit_id room lim (small _)
  obtain ⟨i,hi⟩ := sample big spot (show 0≤1 by decide)
  obtain ⟨j,hj⟩ := sample big spot (show 1≤1 by decide)
  change (rowGoal n).1 i=left n m at hi
  change (rowGoal n).1 j=right n m at hj
  have ne : i≠j := by intro e; subst j; exact apart n m (hi.symm.trans hj)
  let x := board n s f k
  let y := board n s f (k+1)
  have a : x.1 i=left n m := by
    change paint n s f k ((rowGoal n).1 i)=_
    rw [hi]
    exact later n small (Nat.le_refl _) (by decide)
  have b : x.1 j=right n m := by
    change paint n s f k ((rowGoal n).1 j)=_
    rw [hj]
    exact later n small (Nat.le_refl _) (by decide)
  have z (v) : y.1 v=turn n m (x.1 v) := rfl
  have unique (p q) (e : x.1 p=x.1 q) : p=q :=
    (goal_full (n:=n) (by omega)).1.unique _ _ (inject n s f k e)
  let F := weight (rowGoal n) x
  let G := weight (rowGoal n) y
  have rest (t) (u : t≠i) (v : t≠j) : F t=G t := by
    have same : y.1 t=x.1 t := by
      rw [z]
      exact quiet (fun h => u (unique _ _ (h.trans a.symm)))
        (fun h => v (unique _ _ (h.trans b.symm)))
    simp only [F,G,weight,same]
  have fi : F i=0 := by simp [F,weight,hi,a,md]
  have fj : F j=0 := by simp [F,weight,hj,b,md]
  have gi : G i=1 := by simp only [G,weight,hi,z,a,hit,unit]
  have gj : G j=1 := by simp only [G,weight,hj,z,b,sent]; rw [md_symm,unit]
  have bill := transfer_pair F G ne rest
  change total ((labels n).map G)=total ((labels n).map F)+2
  omega

theorem score_all (big : 5≤n) (room : r*s≤n/2*(n/2)) (small : ∀ i, f i<s)
    (lim : k≤r) : score n (board n s f k)=2*k := by
  induction k with
  | zero => exact zero_score n
  | succ k ih =>
    rw [score_step big room small lim,ih (by omega)]
    omega

theorem double (big : 5≤n) (room : r*s≤n/2*(n/2)) (small : ∀ i, f i<s)
    (lim : k+2≤r) (ok : Filled n (board n s f k)) :
    ∃ l, l≤5632*n ∧ Walk (RealEdge n) (board n s f k) l (board n s f (k+2)) := by
  have a := fit_id room (show k<r by omega) (small k)
  have b := fit_id room (show k+1<r by omega) (small (k+1))
  have x := (ready big room small (show k≤r by omega)).1
  exact pair_bound big ok (in_board big a (show 0≤1 by decide))
    (in_board big a (show 1≤1 by decide)) (in_board big b (show 0≤1 by decide))
    (in_board big b (show 1≤1 by decide))
    (by rw [x]; exact no_blank big a 0) (by rw [x]; exact no_blank big a 1)
    (by rw [x]; exact no_blank big b 0) (by rw [x]; exact no_blank big b 1)
    (apart _ _) (apart _ _)

theorem steps (big : 5≤n) (room : r*s≤n/2*(n/2)) (small : ∀ i, f i<s)
    (lim : 2*k≤r) : ∃ l, l≤5632*n*k ∧ Walk (RealEdge n) (rowGoal n) l (board n s f (2*k)) := by
  induction k with
  | zero => exact ⟨0,Nat.zero_le _,.root⟩
  | succ k ih =>
    rw [Nat.mul_succ] at lim ⊢
    obtain ⟨l,cap,p⟩ := ih (by omega)
    obtain ⟨j,d,q⟩ := double big room small lim (walk_full (goal_full (by omega)) p)
    rw [Nat.mul_succ]
    exact ⟨l+j,by omega,p.join q⟩

theorem solve (big : 5≤n) (room : r*s≤n/2*(n/2)) (small : ∀ i, f i<s)
    (even : r%2=0) : Filled n (board n s f r) ∧
      ∃ l, l≤2816*n*r ∧ Walk (RealEdge n) (board n s f r) l (rowGoal n) := by
  have e : 2*(r/2)=r := by omega
  obtain ⟨l,h,p⟩ := steps big room small (Nat.le_of_eq e)
  rw [e] at p
  have g : 5632*n*(r/2)=2816*n*r := by
    rw [show 5632=2816*2 by decide,Nat.mul_right_comm 2816 2 n,Nat.mul_assoc,e]
  rw [g] at h
  exact ⟨walk_full (goal_full (by omega)) p,l,h,reverse_path p⟩

#print axioms score_all
#print axioms solve
end Geo.Basin.Heat
