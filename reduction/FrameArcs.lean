-- SPDX-License-Identifier: MIT
import FrameEdge

/-! 主框所有有向弧的路径和方向。分主圈、上沿真/假弧、下沿真/假弧及逆圈。 -/
namespace RibbonLayout.Frame
open TileCharge Ribbon Bosboom Path
variable {X C : Type} {u : FrameSpec X C}
variable [DecidableEq X] [DecidableEq C]
variable (a : Axes u) (n : Nat)

theorem stemFits : Fits a n (.link (.var u.root)) stem := by
  have leftPt : fromPt a n (.link (.var u.root))=origin := by
    simp [fromPt,FrameSpec.head]
  have rightPt : toPt a n (.link (.var u.root))=(170,yTop) := by
    change (xIn a u.root,yTop)=_
    rw [xIn,a.first]; rfl
  refine Fits.stroke a n stem_path leftPt rightPt ?_
  intro p h d f
  have ne : p.1≠170 ∨ p.2≠yTop := by
    by_cases e : p.1=170
    · exact .inr (fun t => f (Prod.ext e t))
    exact .inl e
  simp only [yTop] at h ne
  exact .beginAt (by omega) (by omega) (by omega) (by unfold yTop; omega) d

theorem upperFits (x : X) : Fits a n (.link (.var x)) (route a n (.link (.var x))) := by
  simp only [route]
  split
  · rename_i eq; subst x; exact stemFits a n
  rename_i ne
  obtain ⟨y,p,t⟩ := a.upper x ne
  have back : u.order.next (.var y)=.var x := by rw [←p,u.order.right]
  have ends : Adjacent u (.link (.var x)) (.varOut y) (.varIn x) := by
    left
    simp [FrameSpec.head,FrameSpec.tail,ne,p,mainOut,mainIn]
  refine gapFits a n ends (by simp only [trackRight,back]) rfl (a.hi y-1) (xOut_eq a y) ?_
  change L (a.lo x)=L (a.hi y-1+1)
  have := a.nonempty y
  exact congrArg L (by omega)

theorem lowerFits (z : Port C) :
    Fits a n (.link (.seg z.1 z.2)) (route a n (.link (.seg z.1 z.2))) := by
  simp only [route]
  rcases a.lower z with ⟨x,p,t,b⟩|⟨v,p,b⟩
  · rw [if_pos b]
    have leftPt : fromPt a n (.link (.seg z.1 z.2))=(U u.columns,yTop) := by
      simp [fromPt,FrameSpec.head,p,mainOut,loc,xOut,t]
    have rightPt : toPt a n (.link (.seg z.1 z.2))=(U u.columns,yBottom n) := by
      change (R (u.botColumn z),yBottom n)=_
      unfold R centerX U
      exact Prod.ext (by simp only; omega) rfl
    refine Fits.stroke a n (knee_path _ _) leftPt rightPt ?_
    intro w h left right
    have k := boxHeight n
    have l : U u.columns<w.1 := by
      apply Classical.byContradiction
      intro bad
      have e : w.1=U u.columns := by omega
      have q : w.2≠yTop := fun u => left (Prod.ext e u)
      have r : w.2≠yBottom n := fun u => right (Prod.ext e u)
      omega
    exact .corner z b l (by omega) (by omega) (by omega) (by omega)
  have lt := a.botLess v
  rw [if_neg (by change u.botColumn z+1≠u.columns; omega)]
  have ends : Adjacent u (.link (.seg z.1 z.2)) (.segIn z) (.segOut v) := by
    right
    simp [FrameSpec.head,FrameSpec.tail,p,mainOut,mainIn]
  exact gapFits a n ends rfl rfl (u.botColumn z) rfl (congrArg L b.symm)

theorem roofFits (x : X) : Fits a n (.outer x) (route a n (.outer x)) := by
  have enough : xIn a x+2≤xOut a x := by
    have := a.nonempty x
    unfold xIn xOut L U centerX
    omega
  refine Fits.stroke a n (roof_path enough) rfl rfl ?_
  intro p h l r
  have below : p.2<yTop := by
    have lx : p.2=yTop → p.1≠xIn a x := fun u e => l (Prod.ext e u)
    have rx : p.2=yTop → p.1≠xOut a x := fun u e => r (Prod.ext e u)
    by_cases t : p.2=yTop
    · have := lx t; have := rx t; unfold yTop at t; omega
    simp only [yTop] at h t ⊢
    omega
  exact .above x (by omega) (by omega) (by omega) below


theorem nextFits (z : Port C) : Fits a n (.topNext z) (flat a n (.topNext z)) := by
  have s := a.follow z
  cases t : u.later z with
  | none =>
    rw [t] at s
    change u.topColumn z+1=a.hi (u.owner z) at s
    have ends : Adjacent u (.topNext z) (.north z 3) (.varOut (u.owner z)) :=
      .inl ⟨rfl,by simp [FrameSpec.tail,t]⟩
    apply shortFits a n ends rfl rfl
    change centerX (u.topColumn z)+18+12=U (a.hi (u.owner z))
    unfold centerX U
    omega
  | some v =>
    rw [t] at s
    change u.topColumn z+1=u.topColumn v ∧ u.owner v=u.owner z at s
    have ends : Adjacent u (.topNext z) (.north z 3) (.north v 0) :=
      .inl ⟨rfl,by simp [FrameSpec.tail,t]⟩
    refine flatFits a n ends rfl rfl ?_ ?_
    · change centerX (u.topColumn z)+18+2≤centerX (u.topColumn v)+(-18)
      unfold centerX
      omega
    change Clear a n yTop (centerX (u.topColumn z)+18) (centerX (u.topColumn v)+(-18))
    rw [←Int.sub_eq_add_neg]
    exact longClear a n z v s.1 s.2

theorem auxForward (z : Port C) : Fits a n (.startAux z) (route a n (.startAux z)) := by
  let x := branchIn (u:=u) z
  have step := vert x (show yBottom n+2≤yBottom n+30 by omega)
  refine Fits.stroke a n step rfl rfl ?_
  intro p h l r
  have t : p.2≠yBottom n := fun e => l (Prod.ext h.1 e)
  have b : p.2≠yBottom n+30 := fun e => r (Prod.ext h.1 e)
  exact .post z true h.1 (by omega) (by omega)

theorem auxBackward (z : Port C) : Fits a n (.returnAux z) (route a n (.returnAux z)) := by
  let x := branchOut (u:=u) z
  have step := vert x (show yBottom n+2≤yBottom n+30 by omega)
  refine Fits.stroke a n step.flip rfl rfl ?_
  intro p h r l
  have t : p.2≠yBottom n := fun e => l (Prod.ext h.1 e)
  have b : p.2≠yBottom n+30 := fun e => r (Prod.ext h.1 e)
  exact .post z false h.1 (by omega) (by omega)

theorem auxLoop (j : C) (i : Three) :
    Fits a n (.backAux (j,i)) (route a n (.backAux (j,i))) := by
  simp only [route]
  split
  · rename_i eq
    subst i
    have t := triple_span a j
    have b : branchOut (u:=u) (j,.c)+2≤branchIn (u:=u) (j,.a) := by omega
    refine Fits.stroke a n (lap_path (yBottom n+30) b) rfl rfl ?_
    intro p h r l
    have top : yBottom n+30<p.2 := by
      by_cases e : p.2=yBottom n+30
      · have sl : p.1≠branchOut (u:=u) (j,.c) := fun t => l (Prod.ext t e)
        have sr : p.1≠branchIn (u:=u) (j,.a) := fun t => r (Prod.ext t e)
        omega
      omega
    exact .below j (by omega) (by omega) top (by omega)
  rename_i ne
  have e := pair_span a (j:=j) ne
  exact gapFits a n (v:=.auxOut (j,i)) (w:=.auxIn (j,pred i)) (.inl ⟨rfl,rfl⟩)
    rfl rfl (u.botColumn (j,i)) rfl (congrArg L e.symm)


theorem fit (e : FrameArc X C) : Fits a n e (route a n e) := by
  cases e with
  | link v =>
    cases v with
    | var x => exact upperFits a n x
    | seg j i => exact lowerFits a n (j,i)
  | outer x => exact roofFits a n x
  | entry x =>
    refine shortFits a n (v:=.varIn x) (w:=.north (u.initial x) 0)
      (.inl ⟨rfl,rfl⟩) rfl rfl ?_
    change L (a.lo x)+12=centerX (u.topColumn (u.initial x))+(-18)
    rw [a.enter,L]; omega
  | topBack z =>
    refine shortFits a n (v:=.north z 0) (w:=.north z 1)
      (.inr ⟨rfl,rfl⟩) rfl rfl ?_
    simp [loc,topPort,offset]; omega
  | topMid z =>
    refine shortFits a n (v:=.north z 1) (w:=.north z 2)
      (.inl ⟨rfl,rfl⟩) rfl rfl ?_
    simp [loc,topPort,offset]; omega
  | topReverse z =>
    refine shortFits a n (v:=.north z 2) (w:=.north z 3)
      (.inr ⟨rfl,rfl⟩) rfl rfl ?_
    simp [loc,topPort,offset]; omega
  | topNext z => exact nextFits a n z
  | botEntry z =>
    refine shortFits a n (v:=.south z 3) (w:=.segIn z)
      (.inr ⟨rfl,rfl⟩) rfl rfl ?_
    simp [loc,bottomPort,offset,branchIn,R]; omega
  | botBack z =>
    refine shortFits a n (v:=.south z 2) (w:=.south z 3)
      (.inl ⟨rfl,rfl⟩) rfl rfl ?_
    simp [loc,bottomPort,offset]; omega
  | botMid z =>
    refine shortFits a n (v:=.south z 1) (w:=.south z 2)
      (.inr ⟨rfl,rfl⟩) rfl rfl ?_
    simp [loc,bottomPort,offset]; omega
  | botReverse z =>
    refine shortFits a n (v:=.south z 0) (w:=.south z 1)
      (.inl ⟨rfl,rfl⟩) rfl rfl ?_
    simp [loc,bottomPort,offset]; omega
  | botEnd z =>
    refine shortFits a n (v:=.segOut z) (w:=.south z 0)
      (.inr ⟨rfl,rfl⟩) rfl rfl ?_
    simp [loc,branchOut,L,bottomPort,offset]; omega
  | startAux z => exact auxForward a n z
  | returnAux z => exact auxBackward a n z
  | crossAux z =>
    refine flatFits a n (v:=.auxIn z) (w:=.auxOut z)
      (.inl ⟨rfl,rfl⟩) rfl rfl ?_ (lowerClear a n (u.botColumn z))
    simp [loc,branchIn,branchOut,R,L]; omega
  | backAux z => exact auxLoop a n z.1 z.2

#print axioms fit

end RibbonLayout.Frame
