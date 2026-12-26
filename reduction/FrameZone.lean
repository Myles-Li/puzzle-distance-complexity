-- SPDX-License-Identifier: MIT
import FrameGap

/-! 给每个严格内点分配唯一的弧。六类区域只在边界相接。
    这里也排除了内部与端点相交以及交换层侵入主框。 -/
namespace RibbonLayout.Frame
open TileCharge Ribbon Bosboom
variable {X C : Type} {u : FrameSpec X C}
variable (a : Axes u) (n : Nat) {p : Cell} {e f : FrameArc X C}

def pillar (u : FrameSpec X C) (z : Port C) (b : Bool) :=
  if b then branchIn (u:=u) z else branchOut (u:=u) z

def pillarArc (z : Port C) (b : Bool) : FrameArc X C :=
  if b then .startAux z else .returnAux z

inductive Zone (a : Axes u) (n : Nat) (p : Cell) : FrameArc X C → Prop where
  | beginAt (lx : 0≤p.1) (rx : p.1<170) (ly : 0≤p.2) (ry : p.2≤yTop) (ne : p≠origin) :
      Zone a n p (.link (.var u.root))
  | above (x : X) (l : xIn a x≤p.1) (r : p.1≤xOut a x) (t : 0≤p.2) (b : p.2<yTop) :
      Zone a n p (.outer x)
  | corner (z : Port C) (last : u.botColumn z+1=u.columns)
      (l : U u.columns<p.1) (r : p.1≤U u.columns+100)
      (t : yTop≤p.2) (b : p.2≤yBottom n)
      (side : p.1=U u.columns+100 ∨ p.2=yTop ∨ p.2=yBottom n) : Zone a n p (.link (.seg z.1 z.2))
  | flat {e : FrameArc X C} (info : Horizontal a n e p) : Zone a n p e
  | post (z : Port C) (b : Bool) (x : p.1=pillar u z b)
      (top : yBottom n<p.2) (bot : p.2<yBottom n+30) : Zone a n p (pillarArc z b)
  | below (j : C) (l : branchOut (u:=u) (j,.c)≤p.1) (r : p.1≤branchIn (u:=u) (j,.a))
      (t : yBottom n+30<p.2) (b : p.2≤yBottom n+60) : Zone a n p (.backAux (j,.a))

theorem pillar_bound (z : Port C) (b : Bool) :
    170≤pillar u z b ∧ pillar u z b≤U u.columns := by
  have := a.botLess z
  cases b <;> simp only [pillar,branchOut,branchIn,Bool.false_eq_true,if_true,if_false,
    L,R,centerX,U] <;> omega

theorem pillar_one {v z : Port C} {b t : Bool} (h : pillar u v b=pillar u z t) :
    v=z ∧ b=t := by
  cases b <;> cases t <;> simp [pillar,branchOut,branchIn,L,R,centerX] at h ⊢
  all_goals first | omega | apply a.botOne; omega

theorem boxHeight (n : Nat) : yTop<yBottom n := by
  unfold yTop yBottom H
  omega

theorem rightMargin : 170≤U u.columns := by
  have := group_bounds a u.root
  omega

theorem Zone.split (h : Zone a n p e) :
    (e=.link (.var u.root) ∧ p.1<170) ∨
    (170≤p.1 ∧ p.1≤U u.columns ∧ p.2<yTop ∧
      ∃ x, e=.outer x ∧ xIn a x≤p.1 ∧ p.1≤xOut a x) ∨
    (U u.columns<p.1 ∧ ∃ z : Port C, e=.link (.seg z.1 z.2) ∧ u.botColumn z+1=u.columns) ∨
    Horizontal a n e p ∨
    (170≤p.1 ∧ p.1≤U u.columns ∧ yBottom n<p.2 ∧ p.2<yBottom n+30 ∧
      ∃ z b, e=pillarArc z b ∧ p.1=pillar u z b) ∨
    (170≤p.1 ∧ p.1≤U u.columns ∧ yBottom n+30<p.2 ∧
      ∃ j, e=.backAux (j,.a) ∧ branchOut (u:=u) (j,.c)≤p.1 ∧
        p.1≤branchIn (u:=u) (j,.a)) := by
  cases h with
  | beginAt _ r => exact .inl ⟨rfl,r⟩
  | above x l r _ b =>
    have := group_bounds a x
    exact .inr (.inl ⟨by omega,by omega,b,x,rfl,l,r⟩)
  | corner z last l => exact .inr (.inr (.inl ⟨l,z,rfl,last⟩))
  | flat i => exact .inr (.inr (.inr (.inl i)))
  | post z b x lo hi =>
    have := pillar_bound a z b
    exact .inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,lo,hi,z,b,rfl,x⟩))))
  | below j l r t =>
    have h₁ : 170≤branchOut (u:=u) (j,.c) := (pillar_bound a (j,.c) false).1
    have h₂ : branchIn (u:=u) (j,.a)≤U u.columns := (pillar_bound a (j,.a) true).2
    exact .inr (.inr (.inr (.inr (.inr ⟨by omega,by omega,t,j,rfl,l,r⟩))))

theorem horizontal_only (h : Horizontal a n e p) (k : Zone a n p f) : e=f := by
  obtain ⟨y,l,r,_⟩ := horizontal_info a n h
  have := boxHeight n
  rcases k.split a n with g|g|g|g|g|g
  all_goals first | exact horizontal_unique a n h g | omega

set_option maxHeartbeats 500000 in
theorem Zone.unique (h : Zone a n p e) (k : Zone a n p f) : e=f := by
  have := rightMargin a
  have := boxHeight n
  rcases h.split a n with r|r|r|r|r|r <;> rcases k.split a n with s|s|s|s|s|s
  all_goals first
    | exact horizontal_only a n r k
    | exact (horizontal_only a n s h).symm
    | exact r.1.trans s.1.symm
    | omega
    | skip
  · obtain ⟨_,_,_,x,rfl,l,r⟩ := r
    obtain ⟨_,_,_,y,rfl,m,t⟩ := s
    by_cases e : x=y
    · rw [e]
    have := group_gap a e
    omega
  · obtain ⟨_,x,rfl,l⟩ := r
    obtain ⟨_,y,rfl,m⟩ := s
    have eq := a.botOne x y (by omega)
    rw [eq]
  · obtain ⟨_,_,_,_,x,b,rfl,l⟩ := r
    obtain ⟨_,_,_,_,y,t,rfl,m⟩ := s
    obtain ⟨rfl,rfl⟩ := pillar_one a (l.symm.trans m)
    rfl
  obtain ⟨_,_,_,x,rfl,l,r⟩ := r
  obtain ⟨_,_,_,y,rfl,m,t⟩ := s
  by_cases e : x=y
  · rw [e]
  have := triple_gap a e
  omega


theorem Zone.bounds (h : Zone a n p e) : InBox (frameBound u.columns n) p := by
  have y := boxHeight n
  unfold InBox frameBound
  cases h with
  | beginAt => unfold yBottom yTop H at *; omega
  | above x =>
    have := group_bounds a x
    simp only [yTop,yBottom,H,U] at *
    omega
  | corner _ =>
    have := rightMargin a
    simp only [yTop,yBottom,H,U] at *
    omega
  | flat t =>
    have := horizontal_info a n t
    simp only [yTop,yBottom,H,U] at *
    omega
  | post z b =>
    have := pillar_bound a z b
    simp only [yTop,yBottom,H,U] at *
    omega
  | below j =>
    have h₁ : 170≤branchOut (u:=u) (j,.c) := (pillar_bound a (j,.c) false).1
    have h₂ : branchIn (u:=u) (j,.a)≤U u.columns := (pillar_bound a (j,.a) true).2
    simp only [yTop,yBottom,H,U] at *
    omega

theorem Zone.off (h : Zone a n p e) : p≠origin := by
  intro eq
  subst p
  cases h with
  | beginAt _ _ _ _ ne => exact ne rfl
  | above x =>
    have := group_bounds a x
    simp only [origin] at *
    omega
  | corner => simp only [origin,yTop] at *; omega
  | flat t =>
    have := horizontal_info a n t
    simp only [origin] at *
    omega
  | post => simp only [origin,yBottom,H] at *; omega
  | below => simp only [origin,yBottom,H] at *; omega

theorem Zone.noVertex (h : Zone a n p e) (v : FrameVertex X C) : p≠loc a n v := by
  intro eq
  subst p
  have b := vertex_track a n v
  have := boxHeight n
  rcases h.split a n with t|t|t|t|t|t
  all_goals first | exact (horizontal_info a n t).2.2.2.1 v rfl | omega

theorem Zone.noBelt (h : Zone a n p e) : ¬belt u.columns n p := by
  have y := boxHeight n
  have x : ∀ j i, j<u.columns → 170≤centerX j+offset i ∧
      centerX j+offset i≤U u.columns := by
    intro j i b
    have t := offset_bound i
    unfold centerX U
    omega
  cases h with
  | flat t => exact (horizontal_info a n t).2.2.2.2
  | beginAt | above | post | below | corner =>
    rintro (⟨lx,ly,ry⟩ | ⟨j,lt,i,eq⟩)
    · simp only [U] at *; omega
    have := x j i lt
    rcases eq with rfl|rfl <;> simp only [topPort,bottomPort] at * <;> omega

end RibbonLayout.Frame
