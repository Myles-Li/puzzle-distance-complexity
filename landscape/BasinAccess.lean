/-
SPDX-License-Identifier: MIT
把空格送到指定位置后，只要局部净置换固定了所有接近路径上的格子，
就可以沿原路退回。此引理不要求接近路径以外的标签已经就位。
-/
import BasinBounds
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1050000
variable {n k l : Nat} {x y z : Normal n} {f : XY → XY} {P : XY → Prop} {a b : XY}

theorem walk_full (ok : Filled n x) (p : Walk (RealEdge n) x k y) : Filled n y := by
  induction p with
  | root => exact ok
  | snoc _ e ih => exact advance ih e

theorem image_edge (p : RealEdge n x y) (ok : Filled n (image f x))
    (inj : ∀ i j, f i=f j → i=j) (s : f x.2=x.2) (t : f y.2=y.2) :
    RealEdge n (image f x) (image f y) := by
  refine ⟨ok.1,by simp only [image,t]; exact p.2.1,by simp only [image,s,t]; exact p.2.2.1,
    ?_,?_⟩
  · funext i
    simp only [image,p.2.2.2.1,scatter]
    by_cases eq : x.1 i=y.2
    · rw [if_pos eq,if_pos (by rw [eq])]
    rw [if_neg eq,if_neg (fun e => eq (inj _ _ e))]
  obtain ⟨i,hit⟩ := p.2.2.2.2
  exact ⟨i,congrArg f hit⟩

inductive Along (n : Nat) (P : XY → Prop) (x : Normal n) : Nat → Normal n → Prop where
  | start (clear : P x.2) : Along n P x 0 x
  | step {k : Nat} {y z : Normal n} (prev : Along n P x k y)
      (edge : RealEdge n y z) (clear : P z.2) : Along n P x (k+1) z

theorem Along.path (p : Along n P x k y) : Walk (RealEdge n) x k y := by
  induction p with
  | start => exact .root
  | step _ e _ ih => exact .snoc ih e

theorem Along.last (p : Along n P x k y) : P y.2 := by
  cases p with
  | start h => exact h
  | step _ _ h => exact h

theorem Along.join (p : Along n P x k y) (q : Along n P y l z) : Along n P x (k+l) z := by
  induction q with
  | start => exact p
  | step _ e h ih => exact .step ih e h

theorem Along.returning (p : Along n P x k y) (ok : Filled n (image f y))
    (inj : ∀ i j, f i=f j → i=j) (fixed : ∀ v, P v → f v=v) :
    Walk (RealEdge n) (image f y) k (image f x) := by
  induction p with
  | start => exact .root
  | step p e last ih =>
    have edge := image_edge (edge_rev e) ok inj (fixed _ last) (fixed _ p.last)
    exact Walk.cons edge (ih (advance ok edge))

theorem Along.loop (p : Along n P x k y) (ok : Filled n x)
    (q : Walk (RealEdge n) y l (image f y))
    (inj : ∀ i j, f i=f j → i=j) (fixed : ∀ v, P v → f v=v) :
    Walk (RealEdge n) x (k+l+k) (image f x) :=
  (p.path.join q).join (p.returning (walk_full (walk_full ok p.path) q) inj fixed)


theorem travel (ok : Filled n x) (target : InBoard n b)
    (clear : ∀ v, md x.2 v+md v b=md x.2 b → P v) :
    ∃ y, y.2=b ∧ Along n P x (md x.2 b) y := by
  generalize cost : md x.2 b=k
  induction k generalizing b with
  | zero =>
    have e : x.2=b := by unfold md at cost; exact Prod.ext (by omega) (by omega)
    exact ⟨x,e,.start (clear _ (by simp [md]))⟩
  | succ k ih =>
    have first : ∃ v, InBoard n v ∧ Adj v b ∧ md x.2 v=k := by
      have within := ok.1.blank
      unfold InBoard at within target
      unfold md at cost
      by_cases lo : b.1<x.2.1
      · refine ⟨(b.1+1,b.2),?_,.inr ⟨rfl,.inr rfl⟩,?_⟩
        all_goals simp only [InBoard,md]; omega
      by_cases hi : x.2.1<b.1
      · refine ⟨(b.1-1,b.2),?_,.inr ⟨rfl,.inl (by simp)⟩,?_⟩
        all_goals simp only [InBoard,md]; omega
      by_cases left : b.2<x.2.2
      · refine ⟨(b.1,b.2+1),?_,.inl ⟨rfl,.inr rfl⟩,?_⟩
        all_goals simp only [InBoard,md]; omega
      refine ⟨(b.1,b.2-1),?_,.inl ⟨rfl,.inl (by simp)⟩,?_⟩
      all_goals simp only [InBoard,md]; omega
    obtain ⟨v,hv,near,step⟩ := first
    have unit : md v b=1 := by unfold Adj at near; unfold md; omega
    have sub (u) (e : md x.2 u+md u v=md x.2 v) : P u := by
      have p := md_triangle x.2 u b
      have q := md_triangle u v b
      exact clear _ (by omega)
    obtain ⟨y,atV,toV⟩ := ih hv sub step
    have good := walk_full ok toV.path
    have adj : Adj y.2 b := by rw [atV]; exact near
    have ne : b≠y.2 := by intro e; rw [e,atV] at unit; simp [md] at unit
    have edge : RealEdge n y (Belt.next y b) := ⟨good.1,target,adj,rfl,good.2 _ target ne⟩
    exact ⟨Belt.next y b,rfl,toV.step edge (clear b (by simp [md]))⟩

#print axioms Along.loop
#print axioms travel
end Geo.Basin
