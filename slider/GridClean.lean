-- SPDX-License-Identifier: MIT
import GridHead

/-!
尚未分配任何实格管号时，直接从两个粗边材料的来源证明它们不会重叠或共边。
用单格测试函数复用各项位置引理。两个实格可以相同，无须预设全局管位函数存在。
-/
namespace Grid
open TileCharge Physical Coarse
variable {a : Drawing} {d : RootPlan} {b : Scale}
variable {p q x y z : Cell} {i j k v : Nat}

structure Frame (a : Drawing) (d : RootPlan) (b : Scale) : Prop where
  drawing : Valid a d.P d.Q d.g
  bias : d.bias ≤ 1
  distinct : Junction.distinct d.ids
  room : (d.allowance : Int)+100 ≤ b.R

def probe (d : RootPlan) (b : Scale) (x : Cell) (j : Nat) : RootPlan :=
  { d with tube := fun p => if p = x then some j else none, corner := inCorner b }

theorem probe_here (d : RootPlan) (b : Scale) (x : Cell) (j : Nat) :
    (probe d b x j).tube x = some j := by simp [probe]

theorem Ink.project (ink : Ink a d b p q x) (z : Cell) (j : Nat) :
    Ink a (probe d b z j) b p q x := by
  cases ink with
  | line line => exact .line line
  | joint joint => exact .joint joint
  | head head => exact .head head
  | trunk ln h => exact .trunk ln h

theorem Frame.one (f : Frame a d b) (atom : Printed a d b x j) :
    Print a (probe d b x j) b := by
  refine ⟨f.drawing,f.bias,f.distinct,f.room,?_,rfl⟩
  intro y k hy
  simp [probe] at hy
  obtain ⟨eq,eq'⟩ := hy
  subst y k
  obtain ⟨p,q,wire,ink⟩ := atom
  exact ⟨p,q,wire,ink.project _ _⟩

theorem Frame.fits (f : Frame a d b) (wire : a.At p q j) (ink : Ink a d b p q x) :
    b.Fits p q x := (ink.project x j).fits (f.one ⟨_,_,wire,ink⟩)

theorem Frame.encounter (f : Frame a d b) (tx : Printed a d b x j) (ty : Printed a d b y k)
    (diff : j ≠ k) (le : (MD x y : Int) ≤ b.R) :
    (inCorner b x = true ∧ inCorner b y = true) ∨
      ∃ v, a.real v ∧ b.Close (a.fork v).pos x (4*b.R) ∧ b.Close (a.fork v).pos y (4*b.R) := by
  obtain ⟨p,q,px,ix⟩ := tx
  obtain ⟨r,s,ry,iy⟩ := ty
  have ne : ¬ (p = r ∧ q = s) := by
    rintro ⟨rfl,rfl⟩
    exact diff (f.drawing.owner _ _ _ _ px ry)
  obtain ⟨t,u,w,nx,ny⟩ := (f.fits px ix).meet (f.fits ry iy) ne le
  obtain ⟨u',hit⟩ := end_at px u
  obtain ⟨w',hit'⟩ := end_at ry w
  rcases f.drawing.meet _ _ _ _ _ hit hit' diff with eq | ⟨v,real,loc⟩
  · subst t
    exact .inl ⟨nx.corner,ny.corner⟩
  subst t
  exact .inr ⟨v,real,nx,ny⟩

theorem Frame.port (f : Frame a d b) (tx : Printed a d b x j)
    (real : a.real v) (near : b.Close (a.fork v).pos x (4*b.R)) :
    (table b (a.fork v)).located d.D j x :=
  (f.one tx).at_port real near (probe_here _ _ _ _)

theorem Frame.offset (f : Frame a d b) (tx : Printed a d b x j) (hx : inCorner b x = true) :
    (j = d.P ∧ -30 ≤ x.1-x.2 ∧ x.1-x.2 ≤ 30) ∨
    (j = d.Q false ∧ (1900*d.scale : Nat) ≤ x.1-x.2 + 7) ∨
    (j = d.Q true ∧ (1900*d.scale : Nat) ≤ x.2-x.1 + 7) :=
  (f.one tx).offset hx (probe_here _ _ _ _)

theorem port_distance {p : Ports} {D : Nat} {i j : Nat} {x y : Cell} (depth : 0 < D)
    (xx : p.located D i x) (yy : p.located D j y) (diff : i ≠ j)  : 4*D ≤ MD x y + 3 := by
  obtain ⟨xi,xw,xe,xn,xs⟩ := xx
  obtain ⟨yi,yw,ye,yn,ys⟩ := yy
  simp [Ports.ids] at xi yi
  simp only [Junction.east,Junction.west,Junction.north,Junction.south,localize,MD] at *
  rcases xi with i₁ | i₂ | i₃ | i₄ <;> rcases yi with j₁ | j₂ | j₃ | j₄ <;> subst i j
  all_goals
    first | exact False.elim (diff rfl) | skip
  all_goals
    first | have xx := xw rfl | have xx := xe rfl | have xx := xn rfl | have xx := xs rfl
  all_goals
    first | have yy := yw rfl | have yy := ye rfl | have yy := yn rfl | have yy := ys rfl
  all_goals clear xw xe xn xs yw ye yn ys diff
  all_goals omega


theorem Frame.separate (f : Frame a d b)
    (tx : Printed a d b x j) (ty : Printed a d b y k) (near : MD x y ≤ 1) : j = k := by
  by_cases same : j = k
  · exact same
  have room := b.thick
  rcases f.encounter tx ty same (by omega) with ⟨hx,hy⟩ | ⟨v,real,hx,hy⟩
  · have ox := f.offset tx hx
    have oy := f.offset ty hy
    have step : -1 ≤ x.1-x.2-(y.1-y.2) ∧ x.1-x.2-(y.1-y.2) ≤ 1 := by
      unfold MD at near
      omega
    have := d.large
    rcases ox with ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;>
      rcases oy with ⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  have fee := port_distance d.positive (f.port tx real hx) (f.port ty real hy) same
  have := d.large
  unfold RootPlan.D at fee
  omega

theorem Frame.unique (f : Frame a d b)
    (tx : Printed a d b x j) (ty : Printed a d b x k) : j = k :=
  f.separate tx ty (by simp [MD])

#print axioms Frame.encounter
#print axioms Frame.separate
#print axioms Frame.unique

end Grid
