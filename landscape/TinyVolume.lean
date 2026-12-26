/-
SPDX-License-Identifier: MIT
右下角起点的两组互异可达盘面。只走上、左得到 2^(n-1) 个近邻，
在小方格上做独立标记得到 p^p 个低于严格分数门槛的状态。
-/
import TinyMirror
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}


theorem reflected (ok : Filled n x) (home : x.2=(rowGoal n).2)
    (pos : 0<p) (fit : 2*p≤n) (space : 12*p≤R)
    (count : k≤p) (f : Nat → Nat) (valid : ∀ j, f j<p) :
    ∃ y, Filled n y ∧ y.2=(rowGoal n).2 ∧ Written (flip x) (flip y) k f ∧
      score n y≤score n x+4*k ∧ Inside n R x y := by
  induction k with
  | zero =>
    exact ⟨x,ok,home,⟨fun j h => False.elim (Nat.not_lt_zero j h),fun _ _ => rfl⟩,
      Nat.le_refl _,0,.start (by omega)⟩
  | succ k ih =>
    obtain ⟨y,oy,corner,w,budget,j,pre⟩ := ih (by omega)
    let v := site k (f k)
    have bound := valid k
    have start : InBoard n v := by simp only [InBoard,v,site]; omega
    have room : InBoard n (far v) := by simp only [InBoard,far,v,site]; omega
    have step := apply_patch oy corner start room
    have rise := patch_growth oy corner start room
    have dist : md (1,1) v≤4*p-4 := by simp only [md,v,site]; omega
    refine ⟨patch y v,walk_full oy step,patch_home corner start,?_,by omega,
      j+(md (1,1) v+4+md (1,1) v),pre.join (low_path step (by omega))⟩
    rw [patch,twice_flip]
    exact next_written w

theorem volume (ok : Filled n x) (home : x.2=(rowGoal n).2)
    (pos : 0<p) (fit : 2*p≤n) (space : 12*p≤R) : VolumeAtLeast n R (p^p) x := by
  have avail (i : Fin (p^p)) := reflected ok home pos fit space
    (Nat.le_refl p) _ (Mark.choice_small pos i.val)
  let Y := fun i => Classical.choose (avail i)
  have property (i) : Written (flip x) (flip (Y i)) p (Mark.choice p i.val) ∧ Inside n R x (Y i) := by
    have data := Classical.choose_spec (avail i)
    exact ⟨data.2.2.1,data.2.2.2.2⟩
  refine ⟨Y,fun i => (property i).2,?_⟩
  intro i j eq
  have first := (property i).1
  rw [eq] at first
  exact Fin.ext (choice_inj pos i.isLt j.isLt
    (inside_inj (flip_full ok) (at_corner home) fit (choice_small pos i.val) first (property j).1))

theorem binary (ok : Filled n x) (home : x.2=(rowGoal n).2) (pos : 0<n) :
    ∃ Y : Fin (2^(n-1)) → Normal n,
      (∀ i, Walk (RealEdge n) x (n-1) (Y i)) ∧ ∀ i j, Y i=Y j → i=j := by
  have start := flip_full ok
  have fit : Breadth.room n (n-1) (flip x).2 := by rw [at_corner home];simp [Breadth.room];omega
  let Y := fun i : Fin (2^(n-1)) => flip (Breadth.word (n-1) i.val (flip x))
  refine ⟨Y,?_,?_⟩
  · intro i
    have w := flip_walk (Breadth.written start fit i.val)
    rw [twice_flip] at w
    exact w
  intro i j e
  have h := congrArg flip e
  dsimp only [Y] at h
  rw [twice_flip,twice_flip] at h
  exact Fin.ext (Breadth.word_inj start fit i.isLt j.isLt h)

#print axioms volume
#print axioms binary
end Geo.Basin.Tiny
