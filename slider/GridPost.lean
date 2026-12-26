-- SPDX-License-Identifier: MIT
import GridHead
import Divider
import Diagonal

/-!
按实格公式定义开关、左右叶与中心桥。轴为 true 时由转置放置。
预期通过的端点为 z。若 z=false，则将局部坐标旋转半周后统一核查跨切口的一步。
-/
namespace Grid
open TileCharge Physical Coarse Upper

structure Post where
  cut : Divider
  atStep : Int
  z : Bool

namespace Post
variable {u : Post} {b : Scale} {x y : Cell}

def anchor (u : Post) (b : Scale) : Cell :=
  (b.row (along u.cut.axis u.cut.low)+u.atStep,b.row (across u.cut.axis u.cut.low)+1)
def pivot (u : Post) (b : Scale) := coord u.cut.axis (u.anchor b).1 (u.anchor b).2
def point (u : Post) (b : Scale) (x : Cell) : Cell :=
  (along u.cut.axis x - (u.anchor b).1,across u.cut.axis x - (u.anchor b).2)
def frame (u : Post) (b : Scale) (x : Cell) : Cell :=
  if u.z then u.point b x else (1-(u.point b x).1,1-(u.point b x).2)
def bridge (u : Post) (b : Scale) :=
  Corner.flipMark u.cut.axis (Diagonal.bridge (u.anchor b) u.z)
def leaf (u : Post) (b : Scale) (i : Bool) :=
  Corner.flipMark u.cut.axis (Diagonal.leaf (u.anchor b) i)
def Wanted (u : Post) := u.cut.endId u.z

-- 只约束桥片两列是否实占。两个角空隙与其余管外格保持空闲。
def Section (u : Post) (b : Scale) (x : Cell) :=
  (u.point b x).1 ≤ -1 ∨ (u.point b x).1 ≥ 2 ∨
  x ∈ (u.leaf b false).labels ∨ x ∈ (u.leaf b true).labels ∨ x ∈ (u.bridge b).labels

def Internal (u : Post) (b : Scale) :=
  10*b.R+10 ≤ u.atStep ∧ u.atStep ≤ b.L-5*b.R-10

theorem unit (u : Post) (b : Scale) (e : Adj x y) :
    Adj (u.frame b x) (u.frame b y) := by
  cases z : u.z <;> cases i : u.cut.axis <;>
    simp [frame,point,i,z,along,across,Adj] at e ⊢ <;> omega

theorem bridge_lo (u : Post) (b : Scale) : (u.bridge b).lo = u.pivot b := by
  unfold bridge pivot
  cases u.cut.axis <;> rfl

theorem bridge_gate (u : Post) (b : Scale) :
    u.frame b (u.bridge b).g = (1,1) := by
  unfold bridge frame point
  cases u.cut.axis <;> cases u.z <;>
    simp [Corner.flipMark,Diagonal.bridge,Mark.g,Upper.tile,along,across,bit] <;> omega

theorem labels (u : Post) (b : Scale) (x : Cell) :
    x ∈ (u.bridge b).labels ↔ middle (u.point b x) := by
  rw [← Mark.cover]
  simp only [Inside,Mark.rect,bridge_lo,pivot,middle,point]
  cases u.cut.axis <;> simp [along,across,coord] <;> omega

theorem framed (u : Post) (b : Scale) (x : Cell) :
    middle (u.frame b x) ↔ x ∈ (u.bridge b).labels := by
  rw [labels]
  cases z : u.z <;> simp [frame,z,middle] <;> omega

theorem leaf_low (u : Post) (b : Scale) (x : Cell) :
    x ∈ (u.leaf b false).labels ↔
    -1 ≤ (u.point b x).1 ∧ (u.point b x).1 ≤ 0 ∧
    2 ≤ (u.point b x).2 ∧ (u.point b x).2 ≤ 3 := by
  rw [← Mark.cover]
  unfold leaf point
  cases u.cut.axis <;>
    simp [Inside,Mark.rect,Corner.flipMark,Diagonal.leaf,Diagonal.atC,Upper.tile,along,across] <;> omega

theorem leaf_high (u : Post) (b : Scale) (x : Cell) :
    x ∈ (u.leaf b true).labels ↔
    1 ≤ (u.point b x).1 ∧ (u.point b x).1 ≤ 2 ∧
    -2 ≤ (u.point b x).2 ∧ (u.point b x).2 ≤ -1 := by
  rw [← Mark.cover]
  unfold leaf point
  cases u.cut.axis <;>
    simp [Inside,Mark.rect,Corner.flipMark,Diagonal.leaf,Diagonal.atC,Upper.tile,along,across] <;> omega

theorem Section.classify (h : u.Section b x) :
    near_side (u.frame b x) ∨ far_side (u.frame b x) := by
  simp only [Section,leaf_low,leaf_high,labels,middle] at h
  cases z : u.z <;> simp [frame,z,near_side,far_side,middle] <;> omega

theorem Internal.middle_fits (h : u.Internal b) (mem : x ∈ (u.bridge b).labels) :
    Splice b u.cut.axis u.cut.low x := by
  unfold Internal at h
  simp only [labels,middle,point,anchor] at mem
  unfold Splice Scale.Line
  omega

-- 实际移动只需穿过一道共边。远侧含桥块本身。
theorem crossing (sec : u.Section b x) (away : ¬ far_side (u.frame b x))
    (hit : far_side (u.frame b y)) (e : Adj x y) :
    y ∈ (u.bridge b).labels ∧ y ≠ (u.bridge b).g := by
  obtain ⟨mid,diff⟩ := diagonal_cut (sec.classify.resolve_right away) hit (u.unit b e)
  exact ⟨(u.framed b y).mp mid,fun eq => diff (by rw [eq,bridge_gate])⟩

end Post

#print axioms Post.Section.classify
#print axioms Post.crossing

end Grid
