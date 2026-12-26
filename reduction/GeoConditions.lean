-- SPDX-License-Identifier: MIT
import GeoInner

/-! 一圈中从 u 到 w 的右行扫过。槽位左格 d 在边界 [u,w) 内才绕道。
    绕道时静止行两牌各走一步，同行的下一格改变为竖直移动。 -/
namespace Geo
open Classical
variable {X Y Q u w d c : Int} {P : Int → Prop}

def Gaps (P : Int → Prop) := ∀ i j, P i → P j → i<j → i+4≤j

def range (u w : Int) (P : Int → Prop) := ∀ d, P d → u+4≤d ∧ d+4≤w

def hot (u w : Int) (P : Int → Prop) (d : Int) := u≤d ∧ d<w ∧ P d

noncomputable def sweep (X Y u w : Int) (P : Int → Prop) : Flow := fun v =>
  if v.1=X ∧ u<v.2 ∧ v.2≤w then
    if P (v.2-1) then ⟨(Y,v.2),1⟩ else ⟨(X,v.2-1),1⟩
  else if v.1=Y ∧ hot u w P v.2 then ⟨(X,v.2),1⟩
  else if v.1=Y ∧ hot u w P (v.2-1) then ⟨(Y,v.2-1),1⟩
  else ⟨v,0⟩

theorem separated (g : Gaps P) {b : Int} (h : P b) :
    ¬P (b-1) ∧ ¬P (b+1) := by
  exact ⟨fun f => by have := g (b-1) b f h (by omega); omega,
    fun f => by have := g b (b+1) h f (by omega); omega⟩

theorem empty_sweep (X Y u : Int) (P : Int → Prop) : sweep X Y u u P=unit := by
  funext v
  simp only [sweep,hot,unit]
  split <;> first | omega | skip
  split <;> first | omega | skip
  split <;> first | omega | rfl

theorem sweep_X (Y : Int) (P : Int → Prop) (h : u<c) (h' : c≤w) :
    sweep X Y u w P (X,c) = if P (c-1) then ⟨(Y,c),1⟩ else ⟨(X,c-1),1⟩ := by
  simp [sweep,h,h']

theorem sweep_Y (xy : X≠Y) (h : u<c) (h' : c<w) :
    sweep X Y u w P (Y,c) =
      if P c then ⟨(X,c),1⟩ else if P (c-1) then ⟨(Y,c-1),1⟩ else ⟨(Y,c),0⟩ := by
  simp [sweep,hot,Ne.symm xy,show u≤c by omega,h',show u≤c-1 by omega,show c-1<w by omega]

theorem sweep_else (u w : Int) (P : Int → Prop) {v : XY}
    (x : v.1≠X) (y : v.1≠Y) : sweep X Y u w P v=⟨v,0⟩ := by simp [sweep,x,y]

end Geo
