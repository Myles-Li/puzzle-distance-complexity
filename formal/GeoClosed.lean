-- SPDX-License-Identifier: MIT
import GeoFull

/-!
被打乱但标签集合封闭的矩形。若空格初始在外，则首次进入时必有一牌走远。
把矩形抽象为任意满足这条边界距离条件的区域。
-/
open ClearRows Parking OptimalSearch Belt.Reversed
namespace Geo
set_option maxHeartbeats 750000
variable {n k : Nat} {s x y : Normal n} {R : XY → Prop}

def Boundary (R : XY → Prop) :=
  ∀ u v z, ¬R u → R v → R z → Adj u v → md z u=md z v+1

def Untouched (n : Nat) (R : XY → Prop) (x : Normal n) :=
  ¬R x.2 ∧ ∀ i, R ((rowGoal n).1 i) → x.1 i=(rowGoal n).1 i

def ClosedTiles (n : Nat) (R : XY → Prop) (s : Normal n) :=
  (∀ i, R ((rowGoal n).1 i) → R (s.1 i)) ∧
    ∃ i, R ((rowGoal n).1 i) ∧ s.1 i≠(rowGoal n).1 i

theorem score_symm (s : Normal n) :
    score n s=manhattan (labels n) s (rowGoal n) := by
  unfold score manhattan
  have e : weight (rowGoal n) s=weight s (rowGoal n) := by
    funext i; unfold weight md; omega
  rw [e]

theorem untouched_step (ok : Untouched n R x) (e : RealEdge n x y)
    (off : ¬R y.2) : Untouched n R y := by
  refine ⟨off,?_⟩
  intro i h
  have ne : (rowGoal n).1 i≠y.2 := fun u => off (u ▸ h)
  rw [e.2.2.2.1, scatter,ok.2 i h,if_neg ne]

def Outward (n : Nat) (R : XY → Prop) (s : Normal n) :=
  ∀ u v i, ¬R u → R v → (rowGoal n).1 i=v → Adj u v → md (s.1 i) u=md (s.1 i) v+1

theorem crossing (pos : 0<n) (outside : ¬R (rowGoal n).2) (b : Outward n R s)
    (ok : Untouched n R x) (e : RealEdge n x y)
    (inside : R y.2) :
    manhattan (labels n) s y=manhattan (labels n) s x+1 := by
  obtain ⟨vx,gy,adj,move,_⟩ := e
  obtain ⟨i,home⟩ := (goal_full pos).2 _ gy (fun h => outside (h ▸ inside))
  have old : R ((rowGoal n).1 i) := by rw [home]; exact inside
  have hit := (ok.2 i old).trans home
  have land : y.1 i=x.2 := by rw [move]; simp [scatter,hit]
  have rest (j : Number n) (diff : j≠i) : weight s x j=weight s y j := by
    have away : x.1 j≠y.2 := fun u => diff (vx.unique _ _ (u.trans hit.symm))
    unfold weight
    rw [move]
    simp [scatter,away]
  have balance := Belt.transfer (weight s x) (weight s y) (labels n) (clean_labels _) i (complete_labels _ i) rest
  have shift : weight s y i=weight s x i+1 := by
    unfold weight
    rw [hit,land]
    exact b _ _ i ok.1 inside home adj
  unfold manhattan
  omega

theorem no_entry (pos : 0<n) (outside : ¬R (rowGoal n).2) (b : Outward n R s)
    (walk : Walk (RealEdge n) (rowGoal n) k x) :
    score n s+2≤manhattan (labels n) s x+k ∨ Untouched n R x := by
  induction walk with
  | root => exact .inr ⟨outside,fun _ _ => rfl⟩
  | @snoc j y z p e ih =>
    rcases ih with h|u
    · have := md_step (clean_labels n) (complete_labels n) e s
      left; omega
    by_cases inside : R z.2
    · have low := md_walk (clean_labels n) (complete_labels n) p s
      rw [←score_symm] at low
      have := crossing pos outside b u e inside
      left; omega
    exact .inr (untouched_step u e inside)

theorem local_penalty (pos : 0<n) (outside : ¬R (rowGoal n).2) (b : Outward n R s)
    (locked : ClosedTiles n R s) (w : Walk (RealEdge n) s k (rowGoal n)) :
    score n s+2≤k := by
  have p := no_entry pos outside b (reverse_path w)
  rw [md_zero,Nat.zero_add] at p
  apply p.resolve_right
  intro neg
  obtain ⟨i,h,diff⟩ := locked.2
  exact diff (neg.2 i h)

theorem closed_bound (pos : 0<n) (outside : ¬R (rowGoal n).2) (b : Boundary R)
    (locked : ClosedTiles n R s) (w : Walk (RealEdge n) s k (rowGoal n)) :
    score n s+2≤k := by
  refine local_penalty pos outside ?_ locked w
  intro u v i x y home adj
  exact b _ _ _ x y (locked.1 i (by rw [home]; exact y)) adj

theorem rectangle (top bottom left right : Int) :
    Boundary (fun v => top≤v.1 ∧ v.1≤bottom ∧ left≤v.2 ∧ v.2≤right) := by
  intro u v z bad ok yes edge
  unfold Adj at edge
  unfold md
  omega

#print axioms closed_bound
end Geo
