-- SPDX-License-Identifier: MIT
-- 单牌的位移至多 1。但每个反置相邻对，首次触碰时仍要独立多付两步。
import HeatFamily
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Heat
set_option maxHeartbeats 1300000
variable {n r s k i m : Nat} {f : Nat → Nat} {x y : Normal n}

theorem near (n k : Nat) (small : ∀ j, f j<s) (p : XY) :
    md p (paint n s f k p)≤1 := by
  induction k with
  | zero => simp [paint,md]
  | succ k ih =>
    rw [paint]
    let v := k*s+f k
    by_cases a : paint n s f k p=left n v
    · have same : p=left n v :=
        inject n s f k (a.trans (later n small (Nat.le_refl k) (by decide)).symm)
      change md p (turn n v _)≤1
      rw [a,hit,same,unit]
      exact Nat.le_refl _
    by_cases b : paint n s f k p=right n v
    · have same : p=right n v :=
        inject n s f k (b.trans (later n small (Nat.le_refl k) (by decide)).symm)
      change md p (turn n v _)≤1
      rw [b,sent,same,md_symm,unit]
      exact Nat.le_refl _
    rw [quiet a b]
    exact ih

theorem mirror_right (n : Nat) (small : ∀ j, f j<s) (h : i<k) :
    paint n s f k (right n (i*s+f i))=left n (i*s+f i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [paint]
    by_cases same : i=k
    · subst k
      have fixed : paint n s f i (right n (i*s+f i))=right n (i*s+f i) :=
        later n small (Nat.le_refl i) (by decide)
      rw [fixed,sent]
    rw [ih (by omega)]
    exact off n (Nat.ne_of_lt (advance_id (show i<k by omega) (small _) (f k))) (by decide)

def Mirror (x : Normal n) (m : Nat) : Prop :=
  ∃ i j, (rowGoal n).1 i=left n m ∧ x.1 i=right n m ∧
         (rowGoal n).1 j=right n m ∧ x.1 j=left n m

theorem start_pair (big : 5≤n) (room : r*s≤n/2*(n/2))
    (small : ∀ j, f j<s) (h : i<r) : Mirror (board n s f r) (i*s+f i) := by
  have a := fit_id room h (small i)
  obtain ⟨u,hu⟩ := sample big a (show 0≤1 by decide)
  obtain ⟨v,hv⟩ := sample big a (show 1≤1 by decide)
  change (rowGoal n).1 u=left n (i*s+f i) at hu
  change (rowGoal n).1 v=right n (i*s+f i) at hv
  refine ⟨u,v,hu,?_,hv,?_⟩
  · change paint n s f r ((rowGoal n).1 u)=_
    rw [hu,read n small h (small i),if_pos rfl]
  change paint n s f r ((rowGoal n).1 v)=_
  rw [hv,mirror_right n small h]

theorem impossible (n m : Nat) : ¬Mirror (rowGoal n) m := by
  rintro ⟨i,_,a,b,_⟩
  exact apart n m (a.symm.trans b)

theorem untouched (old : Bottom.Held x y) (big : 5≤n)
    (h : m<n/2*(n/2)) (a : Mirror x m) : Mirror y m := by
  obtain ⟨i,j,ai,bi,aj,bj⟩ := a
  refine ⟨i,j,ai,?_,aj,?_⟩
  · rcases old.fixed i with e|clash
    · exact e.trans bi
    have z := clash.1
    rw [bi] at z
    have q : (right n m).1≤(Bottom.base n:Int) := (before big h 1).1
    omega
  rcases old.fixed j with e|clash
  · exact e.trans bj
  have z := clash.1
  rw [bj] at z
  have q : (left n m).1≤(Bottom.base n:Int) := (before big h 0).1
  omega

-- 牌原本离自己的目标一步。另一张牌占着目标，所以首次触碰只能将距离增至二。
theorem price (e : RealEdge n x y) {i j : Number n} (hit : x.1 i=y.2)
    (pair : Adj ((rowGoal n).1 i) (x.1 i)) (taken : x.1 j=(rowGoal n).1 i) :
    score n y=score n x+1 := by
  obtain ⟨ok,_,close,move,_⟩ := e
  have banned : (rowGoal n).1 i≠x.2 := fun eq => ok.apart j (taken.trans eq)
  have land : y.1 i=x.2 := by rw [move]; simp [scatter,hit]
  have same (j : Number n) (diff : j≠i) : weight (rowGoal n) x j=weight (rowGoal n) y j := by
    have away : x.1 j≠y.2 := fun eq => diff (ok.unique _ _ (eq.trans hit.symm))
    unfold weight
    rw [move]
    simp [scatter,away]
  have balance := Belt.transfer (weight (rowGoal n) x) (weight (rowGoal n) y)
    (labels n) (clean_labels n) i (complete_labels _ i) same
  have change : weight (rowGoal n) y i=weight (rowGoal n) x i+1 := by
    have diff : ((rowGoal n).1 i).1≠x.2.1 ∨ ((rowGoal n).1 i).2≠x.2.2 :=
      Classical.or_iff_not_imp_left.mpr (fun u v => banned (Prod.ext (Classical.byContradiction u) v))
    unfold weight md
    rw [land,hit]
    rw [hit] at pair
    rcases pair with ⟨u,h|h⟩|⟨u,h|h⟩ <;>
      rcases close with ⟨w,z|z⟩|⟨w,z|z⟩ <;> omega
  unfold score manhattan
  omega

theorem lost (e : RealEdge n x y) (old : Mirror x m) (now : ¬Mirror y m) :
    (y.2=left n m ∨ y.2=right n m) ∧ score n y=score n x+1 := by
  obtain ⟨i,j,ai,bi,aj,bj⟩ := old
  by_cases a : x.1 i=y.2
  · exact ⟨.inr (a.symm.trans bi),price e a (by rw [ai,bi]; exact adj n m) (bj.trans ai.symm)⟩
  by_cases b : x.1 j=y.2
  · have z : Adj (right n m) (left n m) := .inl ⟨rfl,.inr (by simp [right,left,slot])⟩
    exact ⟨.inl (b.symm.trans bj),price e b (by rw [aj,bj]; exact z) (bi.trans aj.symm)⟩
  apply (now _).elim
  rw [Mirror,e.2.2.2.1]
  exact ⟨i,j,ai,by simp only [scatter,if_neg a]; exact bi,aj,by simp only [scatter,if_neg b]; exact bj⟩

end Geo.Basin.Heat
