/-
SPDX-License-Identifier: MIT
只旋转盘面，不重命名数字。把左上角出发的方格标记路线转为右下角出发，
让整条路线相对标准目标的代价由每次净换位的几何长度控制。
-/
import EscapeSolve
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}


def flip (x : Normal n) := transform n id x

theorem flip_blank (x : Normal n) : (flip x).2=mirror n x.2 := rfl

theorem twice_flip (x : Normal n) : flip (flip x)=x :=
  Prod.ext (funext fun _ => twice n _) (twice n _)

theorem flip_full (ok : Filled n x) : Filled n (flip x) :=
  transform_full _ (fun _ _ h => h) (fun j => ⟨j,rfl⟩) ok

theorem flip_walk (p : Walk (RealEdge n) x k y) : Walk (RealEdge n) (flip x) k (flip y) :=
  transform_walk _ (fun _ _ h => h) (fun j => ⟨j,rfl⟩) p

theorem at_corner (home : x.2=(rowGoal n).2) : (flip x).2=(1,1) := by
  rw [flip_blank,home,show (rowGoal n).2=mirror n (1,1) from (origin_to_goal n).symm,Belt.Reversed.twice]

theorem md_flip (n : Nat) (a b : XY) : md (mirror n a) (mirror n b)=md a b := by
  simp only [md,mirror]
  omega

theorem flip_swap (n : Nat) (a b v : XY) :
    mirror n (swap a b v)=swap (mirror n a) (mirror n b) (mirror n v) := by
  by_cases ha : v=a
  · simp [ha,swap]
  by_cases hb : v=b
  · rw [swap,if_neg ha,if_pos hb,swap,if_neg (mt (mirror_inj _) ha),if_pos (congrArg _ hb)]
  simp [swap,ha,hb,mt (mirror_inj n) ha,mt (mirror_inj n) hb]

def patch (x : Normal n) (a : XY) := flip (image (turn a) (flip x))

theorem patch_eq (x : Normal n) (a : XY) :
    patch x a=image (swap (mirror n (far a)) (mirror n (south a)))
      (image (swap (mirror n (east a)) (mirror n (far a))) x) := by
  apply Prod.ext
  · funext i
    simp only [patch,flip,transform,image,Mark.turn,id_eq,flip_swap,Belt.Reversed.twice]
  simp only [patch,flip,transform,image,Mark.turn,id_eq,flip_swap,Belt.Reversed.twice]

theorem patch_home (home : x.2=(rowGoal n).2) (ha : InBoard n a) :
    (patch x a).2=(rowGoal n).2 := by
  have keep : turn a (1,1)=(1,1) := fixed (by simp only [Mark.patch,InBoard] at *;omega)
  rw [patch,flip_blank]
  simp only [image,at_corner home,keep,origin_to_goal]
  rfl

theorem apply_patch (ok : Filled n x) (home : x.2=(rowGoal n).2)
    (ha : InBoard n a) (hf : InBoard n (far a)) :
    Walk (RealEdge n) x (md (1,1) a+4+md (1,1) a) (patch x a) := by
  have p := flip_walk (carry (flip_full ok) (at_corner home) ha hf)
  rw [twice_flip] at p
  exact p

theorem patch_growth (ok : Filled n x) (home : x.2=(rowGoal n).2)
    (ha : InBoard n a) (hf : InBoard n (far a)) : score n (patch x a)≤score n x+4 := by
  have e := mirror_box (show InBoard n (east a) by simp only [InBoard,east,far] at *;omega)
  have f := mirror_box hf
  have u := mirror_box (show InBoard n (south a) by simp only [InBoard,south,far] at *;omega)
  have off (v : XY) (h : v≠(1,1)) : mirror n v≠x.2 := by
    rw [home,show (rowGoal n).2=mirror n (1,1) from (origin_to_goal n).symm]
    exact mt (mirror_inj n) h
  have ae := off (east a) (by simp [east,InBoard] at ha ⊢;omega)
  have af := off (far a) (by simp [far,InBoard] at ha ⊢;omega)
  have au := off (south a) (by simp [south,InBoard] at ha ⊢;omega)
  have ef : east a≠far a := by simp [east,far];omega
  have fu : far a≠south a := by simp [far,south];omega
  have left := swap_growth ok e f ae af (mt (mirror_inj n) ef)
  have blank : (image (swap (mirror n (east a)) (mirror n (far a))) x).2=x.2 := by
    simp [image,swap,ae.symm,af.symm]
  have right := swap_growth (abstract_filled ok e f) f u (by rw [blank]; exact af)
    (by rw [blank];exact au) (mt (mirror_inj n) fu)
  have de : md (east a) (far a)=1 := by simp [md,east,far];omega
  have du : md (far a) (south a)=1 := by simp [md,far,south];omega
  rw [md_flip,de] at left
  rw [md_flip,du] at right
  rw [patch_eq]
  exact Nat.le_trans right (Nat.add_le_add_right left 2)

#print axioms apply_patch
#print axioms patch_growth
end Geo.Basin.Tiny
