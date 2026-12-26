-- SPDX-License-Identifier: MIT
import FramePlaces

/-! 水平直线的排他性。严格内点既不能是顶点，也不能触碰交换层端口。
    特别处理同一变量相邻两个出现之间跨度 64 的长线段。 -/
namespace RibbonLayout.Frame
open TileCharge Bosboom Ribbon
variable {X C : Type} {u : FrameSpec X C}
variable (a : Axes u) (n : Nat)

def Clear (y l r : Int) : Prop :=
  (∀ v, (loc a n v).2=y → l<(loc a n v).1 → (loc a n v).1<r → False) ∧
  ((y=yTop ∨ y=yBottom n) → ∀ j i, l<centerX j+offset i → centerX j+offset i<r → False)

theorem shortClear (y : Int) (j i : Nat) (bound : i≤5) :
    Clear a n y (L j+12*(i:Int)) (L j+12*(i:Int)+12) := by
  constructor
  · intro v _ lt gt
    obtain ⟨k,_,t,h,e⟩ := vertex_rail a n v
    rw [e] at lt gt
    unfold L centerX at lt gt
    rcases Nat.lt_trichotomy j k with _|rfl|_ <;> omega
  intro _ k t lt gt
  unfold L centerX offset at lt gt
  rcases Nat.lt_trichotomy j k with _|rfl|_ <;> omega

theorem gapClear (y : Int) (j : Nat) : Clear a n y (R j) (L (j+1)) := by
  constructor
  · intro v _ lt gt
    obtain ⟨k,_,t,h,e⟩ := vertex_rail a n v
    rw [e] at lt gt
    simp only [L,R,centerX] at lt gt
    by_cases e : k≤j <;> omega
  intro _ k t lt gt
  simp only [L,R,centerX,offset] at lt gt
  by_cases e : k≤j <;> omega

theorem lowerClear (j : Nat) : Clear a n (yBottom n+30) (L j) (R j) := by
  constructor
  · intro v same lt gt
    cases v <;>
      simp only [loc,branchIn,branchOut,topPort,bottomPort,yTop,yBottom,H,L,R,centerX]
        at same lt gt <;> omega
  intro h
  unfold yBottom yTop H at h
  omega

theorem longClear (z v : Port C) (next : u.topColumn z+1=u.topColumn v)
    (same : u.owner v=u.owner z) :
    Clear a n yTop (centerX (u.topColumn z)+18) (centerX (u.topColumn v)-18) := by
  constructor
  · intro w line lt gt
    have h₁ := a.smaller z
    have h₂ := a.smaller v
    rw [same] at h₂
    cases w with
    | varIn x | varOut x =>
      simp only [loc,xIn,xOut,L,U,centerX] at lt gt
      by_cases eq : x=u.owner z
      · subst x; omega
      have := a.nonempty x
      have := a.disjoint x (u.owner z) eq
      omega
    | north q i =>
      simp only [loc,topPort,offset,centerX] at lt gt
      by_cases e : u.topColumn q≤u.topColumn z <;> omega
    | _ => simp only [loc,bottomPort,yTop,yBottom,H] at line; omega
  intro _ k i lt gt
  unfold centerX offset at lt gt
  by_cases e : k≤u.topColumn z <;> omega

def trackRight (u : FrameSpec X C) : FrameVertex X C → FrameArc X C
  | .varIn x => .entry x
  | .varOut x => .link (u.order.next (.var x))
  | .north z i =>
      if i.val=0 then .topBack z else if i.val=1 then .topMid z
      else if i.val=2 then .topReverse z else .topNext z
  | .segIn z => .link (.seg z.1 z.2)
  | .segOut z => .botEnd z
  | .south z i =>
      if i.val=0 then .botReverse z else if i.val=1 then .botMid z
      else if i.val=2 then .botBack z else .botEntry z
  | .auxIn z => .crossAux z
  | .auxOut z => .backAux z

def Horizontal (e : FrameArc X C) (p : Cell) :=
  ∃ v r, trackRight u v=e ∧ p.2=(loc a n v).2 ∧ (loc a n v).1<p.1 ∧ p.1<r ∧
    r≤U u.columns ∧ Clear a n p.2 (loc a n v).1 r

variable {e f : FrameArc X C} {p : Cell}

theorem horizontal_unique (h : Horizontal a n e p) (k : Horizontal a n f p) : e=f := by
  obtain ⟨v,r,rfl,y,x,x',_,c⟩ := h
  obtain ⟨w,t,rfl,z,b,b',_,d⟩ := k
  have eq : (loc a n v).1=(loc a n w).1 := by
    have first : ¬(loc a n v).1 < (loc a n w).1 := fun h => c.1 w z.symm h (by omega)
    have second : ¬(loc a n w).1 < (loc a n v).1 := fun h => d.1 v y.symm h (by omega)
    omega
  exact congrArg _ (vertex_unique a n v w (Prod.ext eq (y.symm.trans z)))

theorem horizontal_info (h : Horizontal a n e p) :
    (p.2=yTop ∨ p.2=yBottom n ∨ p.2=yBottom n+30) ∧
    170≤p.1 ∧ p.1≤U u.columns ∧
    (∀ v, p≠loc a n v) ∧ ¬belt u.columns n p := by
  obtain ⟨v,r,_,y,x,x',b,c⟩ := h
  obtain ⟨line,lo,_⟩ := vertex_track a n v
  rw [←y] at line
  refine ⟨line,by omega,by omega,?_,?_⟩
  · intro w eq
    subst p
    exact c.1 w rfl x x'
  rintro (⟨_,l,t⟩ | ⟨j,_,i,rfl|rfl⟩)
  · omega
  · exact c.2 (.inl rfl) j i x x'
  exact c.2 (.inr rfl) j i x x'

end RibbonLayout.Frame
