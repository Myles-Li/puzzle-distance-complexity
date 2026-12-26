-- SPDX-License-Identifier: MIT
import FrameIndex

/-! 主框顶点的整数坐标。U 为最右主框顶点的横坐标。 -/
namespace RibbonLayout.Frame
open TileCharge Bosboom Ribbon
variable {X C : Type} {u : FrameSpec X C}
variable (a : Axes u) (n : Nat)

def U (columns : Nat) : Int := 130+100*(columns:Int)
def L (j : Nat) : Int := centerX j-30
def R (j : Nat) : Int := centerX j+30
def xIn (x : X) := L (a.lo x)
def xOut (x : X) := U (a.hi x)
def branchIn (z : Port C) := R (u.botColumn z)
def branchOut (z : Port C) := L (u.botColumn z)

def loc : FrameVertex X C → Cell
  | .varIn x => (xIn a x,yTop)
  | .varOut x => (xOut a x,yTop)
  | .segIn z => (branchIn (u:=u) z,yBottom n)
  | .segOut z => (branchOut (u:=u) z,yBottom n)
  | .auxIn z => (branchOut (u:=u) z,yBottom n+30)
  | .auxOut z => (branchIn (u:=u) z,yBottom n+30)
  | .north z i => topPort (u.topColumn z) i
  | .south z i => bottomPort n (u.botColumn z) i

theorem lo_lt (x : X) : a.lo x<u.columns :=
  Nat.lt_of_lt_of_le (a.nonempty x) (a.fit x)

theorem top_lt (z : Port C) : u.topColumn z<u.columns :=
  Nat.lt_of_lt_of_le (a.smaller z).2 (a.fit _)

theorem xOut_eq (x : X) : xOut a x=R (a.hi x-1) := by
  have := a.nonempty x
  unfold xOut R U centerX
  omega

theorem group_bounds (x : X) : 170≤xIn a x ∧ xIn a x<xOut a x ∧ xOut a x≤U u.columns := by
  have := a.nonempty x
  have := a.fit x
  unfold xIn xOut L centerX U
  omega

theorem group_gap {x y : X} (ne : x≠y) : xOut a x<xIn a y ∨ xOut a y < xIn a x := by
  have := a.disjoint x y ne
  unfold xIn xOut L centerX U
  omega

theorem group_one {x y : X} (eq : xIn a x=xIn a y ∨ xOut a x=xOut a y) : x=y := by
  apply Classical.byContradiction
  intro h
  have := group_gap a h
  have := group_bounds a x
  have := group_bounds a y
  omega

theorem triple_span (j : C) :
    branchOut (u:=u) (j,.c)+260=branchIn (u:=u) (j,.a) := by
  have := a.triple j
  unfold branchOut branchIn L R centerX
  omega

theorem pair_span {j : C} {i : Three} (h : i≠.a) :
    u.botColumn (j,i)+1=u.botColumn (j,pred i) := by
  cases i with
  | a => contradiction
  | b => exact (a.triple j).1
  | c => exact (a.triple j).2

theorem triple_gap {j k : C} (ne : j≠k) :
    branchIn (u:=u) (j,.a)<branchOut (u:=u) (k,.c) ∨
    branchIn (u:=u) (k,.a)<branchOut (u:=u) (j,.c) := by
  have diff (i t : Three) : u.botColumn (j,i)≠u.botColumn (k,t) :=
    fun e => ne (congrArg Prod.fst (a.botOne _ _ e))
  have := diff .a .a
  have := diff .a .b
  have := diff .a .c
  have := diff .b .a
  have := diff .c .a
  have := a.triple j
  have := a.triple k
  unfold branchIn branchOut L R centerX
  omega

theorem vertex_rail (v : FrameVertex X C) :
    ∃ j : Nat, j<u.columns ∧ ∃ i : Nat, i≤5 ∧
      (loc a n v).1 = L j+12*(i:Int) := by
  cases v with
  | varIn x => exact ⟨a.lo x,lo_lt a x,0,by decide,by simp [loc,xIn]⟩
  | varOut x =>
    have := a.fit x
    have := a.nonempty x
    refine ⟨a.hi x-1,by omega,5,by decide,?_⟩
    simp only [loc,xOut_eq]
    simp [R,L]
    omega
  | segIn z | auxOut z =>
    exact ⟨_,a.botLess z,5,by decide,by simp [loc,branchIn,R,L]; omega⟩
  | segOut z | auxIn z =>
    exact ⟨_,a.botLess z,0,by decide,by simp [loc,branchOut]⟩
  | north z i =>
    exact ⟨_,top_lt a z,i.val+1,by omega,by simp [loc,L,topPort,offset]; omega⟩
  | south z i =>
    exact ⟨_,a.botLess z,i.val+1,by omega,by simp [loc,L,bottomPort,offset]; omega⟩

theorem vertex_track (v : FrameVertex X C) :
    ((loc a n v).2=yTop ∨ (loc a n v).2=yBottom n ∨ (loc a n v).2=yBottom n+30) ∧
    170≤(loc a n v).1 ∧ (loc a n v).1≤U u.columns := by
  have y : (loc a n v).2=yTop ∨ (loc a n v).2=yBottom n ∨ (loc a n v).2=yBottom n+30 := by
    cases v <;> simp [loc,topPort,bottomPort]
  obtain ⟨j,h,i,b,e⟩ := vertex_rail a n v
  unfold L centerX at e
  unfold U
  exact ⟨y,by omega⟩

theorem vertex_bounds (v : FrameVertex X C) :
    InBox (frameBound u.columns n) (loc a n v) ∧ loc a n v≠origin := by
  have h := vertex_track a n v
  simp only [yTop,yBottom,H,U] at h
  refine ⟨?_,fun e => ?_⟩
  · unfold InBox frameBound H
    omega
  rw [e] at h
  simp [origin] at h

set_option maxHeartbeats 1500000 in
theorem vertex_unique (v w : FrameVertex X C) (e : loc a n v=loc a n w) : v=w := by
  cases v <;> cases w
  all_goals
    first
    | apply FrameVertex.varIn.injEq _ _ |>.mpr
      exact group_one a (.inl (congrArg Prod.fst e))
    | apply FrameVertex.varOut.injEq _ _ |>.mpr
      exact group_one a (.inr (congrArg Prod.fst e))
    | skip
  all_goals
    simp only [loc,xIn,xOut,L,R,U,branchIn,branchOut,topPort,bottomPort,offset,centerX,
      yTop,yBottom,H,Prod.mk.injEq] at e
    first
    | omega
    | apply congrArg _; apply a.botOne; omega
    | rw [FrameVertex.north.injEq]
      constructor
      · apply a.topOne; omega
      · apply Fin.ext; omega
    | rw [FrameVertex.south.injEq]
      constructor
      · apply a.botOne; omega
      · apply Fin.ext; omega

end RibbonLayout.Frame
