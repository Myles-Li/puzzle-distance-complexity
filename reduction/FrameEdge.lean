-- SPDX-License-Identifier: MIT
import FrameStroke

/-! 从每条实际弧的端点生成正交路径。直线自动按有向弧方向决定正反。 -/
namespace RibbonLayout.Frame
open TileCharge Ribbon Bosboom Path
variable {X C : Type} {u : FrameSpec X C}
variable [DecidableEq X] [DecidableEq C]
variable (a : Axes u) (n : Nat)
variable {e : FrameArc X C} {p : Path} {A B : Cell} {R : Cell → Prop}

def fromPt (e : FrameArc X C) :=
  match u.head e with | none => origin | some v => loc a n v
def toPt (e : FrameArc X C) := loc a n (u.tail e)
def rowLine (A B : Cell) :=
  if A.1<B.1 then right A.2 A.1 B.1 else (right A.2 B.1 A.1).rev
def flat (e : FrameArc X C) := rowLine (fromPt a n e) (toPt a n e)

def route (e : FrameArc X C) : Path :=
  match e with
  | .link (.var x) => if x=u.root then stem else flat a n e
  | .link (.seg j i) =>
    if u.botColumn (j,i)+1=u.columns then knee (U u.columns) n else flat a n e
  | .outer x => roof (xIn a x) (xOut a x)
  | .startAux z => down (branchIn (u:=u) z) (yBottom n) (yBottom n+30)
  | .returnAux z => (down (branchOut (u:=u) z) (yBottom n) (yBottom n+30)).rev
  | .backAux (j,i) =>
    if i=.a then lap (branchOut (u:=u) (j,.c)) (branchIn (u:=u) (j,.a)) (yBottom n+30)
    else flat a n e
  | _ => flat a n e

structure Fits (e : FrameArc X C) (p : Path) : Prop where
  simple : p.Simple
  wide : 2≤p.len
  start : p.start=fromPt a n e
  stop : p.finish=toPt a n e
  zone : ∀ x, p.Interior x → Zone a n x e

theorem Fits.stroke (s : Stroke p A B R) (s₁ : fromPt a n e=A)
    (s₂ : toPt a n e=B) (area : ∀ t, R t → t≠A → t≠B → Zone a n t e) :
    Fits a n e p := by
  refine ⟨s.simple,s.wide,s.start.trans s₁.symm,s.stop.trans s₂.symm,?_⟩
  intro t m
  obtain ⟨h,g,x⟩ := s.interior m
  exact area t h g x

def Adjacent (u : FrameSpec X C) (e : FrameArc X C) (v w : FrameVertex X C) :=
  (u.head e=some v ∧ u.tail e=w) ∨ (u.head e=some w ∧ u.tail e=v)

theorem flatFits {v w : FrameVertex X C} (ends : Adjacent u e v w)
    (key : trackRight u v=e) (line : (loc a n v).2=(loc a n w).2)
    (size : (loc a n v).1+2≤(loc a n w).1)
    (empty : Clear a n (loc a n v).2 (loc a n v).1 (loc a n w).1) :
    Fits a n e (flat a n e) := by
  have far := (vertex_track a n w).2.2
  let l := (loc a n v).1
  let r := (loc a n w).1
  let y := (loc a n v).2
  have area (t : Cell) (h : t.2=y ∧ l≤t.1 ∧ t.1≤r) (left : t≠(l,y))
      (right : t≠(r,y)) : Zone a n t e := by
    have ne : t.1≠l := fun eq => left (Prod.ext eq h.1)
    have nf : t.1≠r := fun eq => right (Prod.ext eq h.1)
    exact .flat ⟨v,r,key,h.1,by change l<t.1; omega,by omega,far,by rw [h.1]; exact empty⟩
  have a₁ : loc a n v=(l,y) := rfl
  have a₂ : loc a n w=(r,y) := Prod.ext rfl line.symm
  have s := horiz y size
  have sm : l<r := by change l+2≤r at size; omega
  rcases ends with ⟨h,t⟩|⟨h,t⟩
  · have start : fromPt a n e=(l,y) := by simp only [fromPt,h]
    have stop : toPt a n e=(r,y) := by rw [toPt,t,a₂]
    simp only [flat,rowLine,start,stop,if_pos sm]
    exact Fits.stroke a n s start stop area
  have start : fromPt a n e=(r,y) := by simp only [fromPt,h]; exact a₂
  have stop : toPt a n e=(l,y) := by rw [toPt,t,a₁]
  simp only [flat,rowLine,start,stop,if_neg (Int.not_lt.mpr (Int.le_of_lt sm))]
  exact Fits.stroke a n s.flip start stop (fun p u r l => area p u l r)

theorem shortFits {v w : FrameVertex X C} (ends : Adjacent u e v w)
    (key : trackRight u v=e) (line : (loc a n v).2=(loc a n w).2)
    (size : (loc a n v).1+12=(loc a n w).1) : Fits a n e (flat a n e) := by
  refine flatFits a n ends key line (by omega) ?_
  obtain ⟨j,_,i,b,eq⟩ := vertex_rail a n v
  rw [←size,eq]
  exact shortClear a n _ _ _ b

theorem gapFits {v w : FrameVertex X C} (ends : Adjacent u e v w)
    (key : trackRight u v=e) (line : (loc a n v).2=(loc a n w).2)
    (j : Nat) (l : (loc a n v).1=RibbonLayout.Frame.R j) (r : (loc a n w).1=L (j+1)) :
    Fits a n e (flat a n e) := by
  refine flatFits a n ends key line ?_ ?_
  · rw [l,r]; unfold RibbonLayout.Frame.R L centerX; omega
  rw [l,r]; exact gapClear _ _ _ _

end RibbonLayout.Frame
