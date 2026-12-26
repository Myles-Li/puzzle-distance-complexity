-- SPDX-License-Identifier: MIT
import BeltMap

/-! 下一圈仍有效的方向条件，以及一圈内四段横移的前提。 -/
open ClearRows OptimalSearch Parking
namespace Belt

variable {T : Type} {d : Data T} {x y z : Box T} {a u w c r j v : Int}

def Good (d : Data T) (a u w : Int) (i : T) (p : P) :=
  u<p.2 → p.2≤w →
    ((p.1=a ∨ p.1=a-1) → (d.goal.1 i).2 ≤ d.L) ∧
    (p.1=a+1 → d.R ≤ (d.goal.1 i).2)

def Ready (d : Data T) (a u w : Int) (x : Box T) :=
  ∀ i, Good d a u w i (x.1 i)

theorem good_lap (s : Slot u w c) {i : T} {p : P} (g : Good d a u w i p) :
    Good d a (u+1) (w-1) i (lap a u w c p) := by
  rcases p with ⟨v,j⟩
  have l := s.left
  have r := s.right
  simp only [Good] at g ⊢
  by_cases va : v=a
  · subst v
    rw [lapA s]
    split
    · simp only; omega
    split
    · simp only; omega
    split <;> simp only <;> omega
  by_cases vc : v=a-1
  · subst v
    rw [lapC s]
    split
    · simp only; omega
    split <;> simp only <;> omega
  by_cases vb : v=a+1
  · subst v
    rw [lapB s]
    split
    · simp only; omega
    split <;> simp only <;> omega
  rw [lapOther va vc vb]
  simp only
  omega

structure LaneOK (d : Data T) (a u w : Int) : Prop where
  top : 2 ≤ a
  bottom : a+1 ≤ d.n
  outerL : 1 ≤ d.L
  outerR : d.R ≤ d.n
  start : d.L ≤ u
  last : w ≤ d.R

theorem LaneOK.inner (g : LaneOK d a u w) : LaneOK d a (u+1) (w-1) :=
  ⟨g.top,g.bottom,g.outerL,g.outerR,by have := g.start; omega,by have := g.last; omega⟩

theorem LaneOK.cell (g : LaneOK d a u w) (ri : a-1≤r ∧ r≤a+1) (ci : u≤j ∧ j≤w) :
    InBoard d.n (r,j) := by
  rcases g with ⟨h,h',l,r',f,k⟩
  simp only [InBoard]; omega

theorem Guard_first (s : Slot u w c) (l : LaneOK d a u w) (rdy : Ready d a u w x) :
    Guard d true x a 1 u c := by
  have ul := l.start
  have wr := l.last
  have uc := s.left
  have cw := s.right
  intro _
  refine ⟨ul,by omega,by omega,by omega,?_⟩
  intro i row h
  unfold Along at h
  exact .inl ⟨rfl,(rdy i (by omega) (by omega)).1 (.inl row)⟩

theorem init_pre {p : P} (e : init a u c p = (a-1,c+1)) : p = (a-1,c+1) := by
  rcases p with ⟨r,j⟩
  by_cases h : r=a
  · subst r
    rw [initA] at e
    have := (Prod.mk.inj e).1
    omega
  by_cases g : r=a-1
  · subst r
    rw [initC] at e
    split at e
    · have := (Prod.mk.inj e).1; omega
    · exact e
  rwa [initOther h g] at e

theorem Guard_archive (s : Slot u w c) (l : LaneOK d a u w) (rdy : Ready d a u w x)
    (act : ∀ i, y.1 i = init a u c (x.1 i)) : Guard d true y (a-1) 1 c (c+1) := by
  have ul := l.start
  have wr := l.last
  have uc := s.left
  have cw := s.right
  intro _
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro i row h
  unfold Along at h
  have eq := init_pre ((act i).symm.trans (Prod.ext row (by simp only; omega)))
  have good := rdy i
  rw [eq] at good
  exact .inl ⟨rfl,(good (by simp only; omega) (by simp only; omega)).1 (.inr rfl)⟩

theorem store_pre {p : P} (cj : c+1 < j)
    (e : storeAt a u c p = (a,j)) : p = (a,j) := by
  rcases p with ⟨r,v⟩
  by_cases h : r=a
  · subst r
    rw [storeA] at e
    split at e
    · have := (Prod.mk.inj e).1; omega
    · have eq := (Prod.mk.inj e).2
      split at eq
      · omega
      · rw [eq]
  by_cases g : r=a-1
  · subst r
    rw [storeC] at e
    split at e
    · have := (Prod.mk.inj e).2; omega
    · split at e <;> have := (Prod.mk.inj e).1 <;> omega
  rwa [storeOther h g] at e

theorem Guard_second (s : Slot u w c) (l : LaneOK d a u w) (rdy : Ready d a u w x)
    (act : ∀ i, y.1 i = storeAt a u c (x.1 i)) : Guard d true y a 1 (c+1) w := by
  have ul := l.start
  have wr := l.last
  have uc := s.left
  have cw := s.right
  intro _
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro i row h
  unfold Along at h
  have eq := store_pre (u:=u) (c:=c) (j:=(y.1 i).2) (by omega)
    ((act i).symm.trans (Prod.ext row rfl))
  have good := rdy i
  rw [eq] at good
  exact .inl ⟨rfl,(good (by simp only; omega) (by simp only; omega)).1 (.inl rfl)⟩

theorem mid_pre {p : P} (s : Slot u w c) (e : mid a u w c p = (a+1,j)) : p = (a+1,j) := by
  rcases p with ⟨r,v⟩
  by_cases h : r=a
  · subst r
    rw [midA s] at e
    split at e <;> have := (Prod.mk.inj e).1 <;> omega
  by_cases g : r=a-1
  · subst r
    rw [midC] at e
    split at e
    · have := (Prod.mk.inj e).1; omega
    · split at e <;> have := (Prod.mk.inj e).1 <;> omega
  by_cases f : r=a+1
  · subst r
    rw [midB] at e
    split at e
    · have := (Prod.mk.inj e).1; omega
    · exact e
  rwa [midOther h g f] at e

theorem Guard_return (s : Slot u w c) (l : LaneOK d a u w) (rdy : Ready d a u w x)
    (act : ∀ i, y.1 i = mid a u w c (x.1 i)) : Guard d true y (a+1) (-1) w (u+1) := by
  have ul := l.start
  have wr := l.last
  have uc := s.left
  have cw := s.right
  intro _
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro i row h
  unfold Along at h
  have eq := mid_pre (j:=(y.1 i).2) s ((act i).symm.trans (Prod.ext row rfl))
  have good := rdy i
  rw [eq] at good
  exact .inr ⟨rfl,(good (by simp only; omega) (by simp only; omega)).2 rfl⟩

end Belt

