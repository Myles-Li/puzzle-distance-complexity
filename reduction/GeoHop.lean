-- SPDX-License-Identifier: MIT
import GeoConditions
import GeoSegment

/-! 单槽从 (X,u) 到 (X,u+1)。空格绕道三步，三个所遇的块各走一步。 -/
namespace Geo
open Classical ClearRows
variable {X Y u w : Int} {P : Int → Prop}

def cornerHop (X Y u : Int) : Flow :=
  compose (line (X,u) (Y,u)) (compose (line (Y,u) (Y,u+1)) (line (Y,u+1) (X,u+1)))

noncomputable def nextHop (X Y u : Int) (P : Int → Prop) : Flow :=
  if P u then cornerHop X Y u else line (X,u) (X,u+1)

theorem cornerHop_eq (adj : X+1=Y ∨ Y+1=X) (u : Int) (v : XY) :
    cornerHop X Y u v =
      if v=(X,u+1) then ⟨(Y,u+1),1⟩
      else if v=(Y,u) then ⟨(X,u),1⟩
      else if v=(Y,u+1) then ⟨(Y,u),1⟩ else ⟨v,0⟩ := by
  have xy : X≠Y := by omega
  have a : Adj (X,u) (Y,u) := .inr ⟨rfl,adj⟩
  have b : Adj (Y,u) (Y,u+1) := .inl ⟨rfl,.inl rfl⟩
  have c : Adj (Y,u+1) (X,u+1) := .inr ⟨rfl,adj.symm⟩
  by_cases f : v=(Y,u)
  · subst v
    simp [cornerHop,compose,line_adj a,line_adj b,line_adj c,xy,Ne.symm xy,show u≠u+1 by omega]
  by_cases g : v=(Y,u+1)
  · subst v
    simp [cornerHop,compose,line_adj a,line_adj b,line_adj c,xy,Ne.symm xy,
      show u≠u+1 by omega,show u+1≠u by omega]
  by_cases h : v=(X,u+1)
  · subst v
    simp [cornerHop,compose,line_adj a,line_adj b,line_adj c,xy]
  simp [cornerHop,compose,line_adj a,line_adj b,line_adj c,f,g,h]


theorem nextHop_X (adj : X+1=Y ∨ Y+1=X) (u c : Int) (P : Int → Prop) :
    nextHop X Y u P (X,c) =
      if c=u+1 then (if P u then ⟨(Y,c),1⟩ else ⟨(X,u),1⟩) else ⟨(X,c),0⟩ := by
  have xy : X≠Y := by omega
  have a : Adj (X,u) (X,u+1) := .inl ⟨rfl,.inl rfl⟩
  by_cases f : P u <;> by_cases g : c=u+1 <;>
    simp [nextHop,f,cornerHop_eq adj,line_adj a,xy,g]

theorem nextHop_Y (adj : X+1=Y ∨ Y+1=X) (u c : Int) (P : Int → Prop) :
    nextHop X Y u P (Y,c) =
      if P u then (if c=u then ⟨(X,u),1⟩ else
        if c=u+1 then ⟨(Y,u),1⟩ else ⟨(Y,c),0⟩) else ⟨(Y,c),0⟩ := by
  have yx : Y≠X := by omega
  have a : Adj (X,u) (X,u+1) := .inl ⟨rfl,.inl rfl⟩
  by_cases f : P u <;> simp [nextHop,f,cornerHop_eq adj,line_adj a,yx]

theorem nextHop_else (adj : X+1=Y ∨ Y+1=X) (u : Int) (P : Int → Prop)
    (v : XY) (x : v.1≠X) (y : v.1≠Y) : nextHop X Y u P v=⟨v,0⟩ := by
  have a : Adj (X,u) (X,u+1) := .inl ⟨rfl,.inl rfl⟩
  rcases v with ⟨r,c⟩
  change r≠X at x
  change r≠Y at y
  by_cases f : P u <;> simp [nextHop,f,cornerHop_eq adj,line_adj a,x,y]

theorem comp_static {f g : Flow} {x : XY} (e : f x=⟨x,0⟩) : compose f g x=g x := by
  simp [compose,e]

theorem comp_stop {f g : Flow} {x : XY} (e : g (f x).pos=⟨(f x).pos,0⟩) :
    compose f g x=f x := by simp [compose,e]

theorem comp_eq {f g : Flow} {x y z : XY} {m n : Nat}
    (a : f x=⟨y,m⟩) (b : g y=⟨z,n⟩) : compose f g x=⟨z,m+n⟩ := by simp [compose,a,b]


theorem pre_sweep (X Y : Int) (P : Int → Prop) {r c : Int} (hc : c<u) :
    sweep X Y u w P (r,c)=⟨(r,c),0⟩ := by
  simp [sweep,hot,show ¬u<c by omega,show ¬u≤c by omega,show ¬u≤c-1 by omega]

theorem hot_succ (P : Int → Prop) {c : Int} (e : c≠u) :
    hot u w P c ↔ hot (u+1) w P c := by
  simp only [hot,show u≤c ↔ u+1≤c by omega]

theorem hop_X (adj : X+1=Y ∨ Y+1=X) (g : Gaps P) (uw : u<w) (c : Int) :
    compose (nextHop X Y u P) (sweep X Y (u+1) w P) (X,c) = sweep X Y u w P (X,c) := by
  have xy : X≠Y := by omega
  by_cases e : c=u+1
  · subst c
    by_cases h : P u
    · have stop : sweep X Y (u+1) w P (Y,u+1)=⟨(Y,u+1),0⟩ := by
        simp [sweep,hot,Ne.symm xy,(separated g h).2,show ¬u+1≤u by omega]
      simp [compose,nextHop_X adj,stop,h,sweep_X Y P (show u<u+1 by omega)
        (show u+1≤w by omega)]
    have stop : sweep X Y (u+1) w P (X,u)=⟨(X,u),0⟩ :=
      pre_sweep _ _ _ (by omega)
    simp [compose,nextHop_X adj,stop,h,sweep_X Y P (show u<u+1 by omega)
      (show u+1≤w by omega)]
  have stay : nextHop X Y u P (X,c)=⟨(X,c),0⟩ := by rw [nextHop_X adj,if_neg e]
  rw [comp_static stay]
  simp [sweep,xy,show u<c ↔ u+1<c by omega]

theorem hop_Y (adj : X+1=Y ∨ Y+1=X) (g : Gaps P) (uw : u<w) (c : Int) :
    compose (nextHop X Y u P) (sweep X Y (u+1) w P) (Y,c) = sweep X Y u w P (Y,c) := by
  have yx : Y≠X := by omega
  by_cases h : P u
  · by_cases e : c=u
    · subst c
      have after : sweep X Y (u+1) w P (X,u)=⟨(X,u),0⟩ := pre_sweep _ _ _ (by omega)
      simp [compose,nextHop_Y adj,h,after]
      simp [sweep,hot,yx,uw,h]
    by_cases f : c=u+1
    · subst c
      have after : sweep X Y (u+1) w P (Y,u)=⟨(Y,u),0⟩ := pre_sweep _ _ _ (by omega)
      simp [compose,nextHop_Y adj,h,after,show u+1≠u by omega]
      simp [sweep,hot,yx,uw,h,(separated g h).2]
    have stay : nextHop X Y u P (Y,c)=⟨(Y,c),0⟩ := by simp [nextHop_Y adj,h,e,f]
    rw [comp_static stay]
    simp [sweep,yx,hot_succ (w:=w) P e,hot_succ (w:=w) P (show c-1≠u by omega)]
  have stay : nextHop X Y u P (Y,c)=⟨(Y,c),0⟩ := by simp [nextHop_Y adj,h]
  rw [comp_static stay]
  have lift (i : Int) : hot u w P i ↔ hot (u+1) w P i := by
    by_cases e : i=u
    · simp [e,h,hot]
    exact hot_succ _ e
  simp [sweep,yx,lift]


theorem split_sweep (adj : X+1=Y ∨ Y+1=X) (g : Gaps P) (uw : u<w) :
    sweep X Y u w P = compose (nextHop X Y u P) (sweep X Y (u+1) w P) := by
  funext v
  rcases v with ⟨r,c⟩
  by_cases x : r=X
  · subst r
    exact (hop_X adj g uw c).symm
  by_cases y : r=Y
  · subst r
    exact (hop_Y adj g uw c).symm
  rw [comp_static (nextHop_else adj u P (r,c) x y)]
  exact (sweep_else u w P (v:=(r,c)) x y).trans
    (sweep_else (u+1) w P (v:=(r,c)) x y).symm

end Geo
