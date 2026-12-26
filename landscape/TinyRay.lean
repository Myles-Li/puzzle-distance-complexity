/-
SPDX-License-Identifier: MIT
从一个盘出发，在去掉第一行和第一列的矩形里，空格单调向上或向左走。
同一首步之后的终盘可递归描述，不同首步之后的终盘集合没有交集。
-/
import TinyCount
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Breadth
variable {top : Bool} {u v : Normal n}

def Quad (v : XY) := 2≤v.1 ∧ 2≤v.2
def Ray (top : Bool) (x y : Normal n) :=
  Quad y.2 ∧ (top=true → y.2=(2,2)) ∧
    ∃ k, Walk (RealEdge n) x k y ∧ level x.2=level y.2+(k:Int)

theorem measure (path : Walk (RealEdge n) x k y)
    (len : level x.2=level y.2+(k:Int)) :
    y.2.1≤x.2.1 ∧ y.2.2≤x.2.2 ∧
      ∀ i, level x.2≤level (x.1 i) → y.1 i=x.1 i := by
  induction path with
  | root => exact ⟨Int.le_refl _,Int.le_refl _,fun _ _ => rfl⟩
  | @snoc k u v p e ih =>
    have low := level_upper (reverse_path p)
    have unit := e.2.2.1
    have d : level u.2=level v.2+1 := by
      unfold Adj at unit
      unfold level at low len ⊢
      omega
    obtain ⟨r,c,keep⟩ := ih (by omega)
    refine ⟨?_,?_,?_⟩
    · unfold Adj at unit;unfold level at d;omega
    · unfold Adj at unit;unfold level at d;omega
    intro i tall
    have ne : u.1 i≠v.2 := by
      rw [keep i tall]
      intro e
      rw [e] at tall
      omega
    rw [e.2.2.2.1]
    rw [scatter,if_neg ne]
    exact keep i tall

theorem Ray.origin (r : Ray top x y) : Quad x.2 := by
  obtain ⟨⟨one,two⟩,_,k,p,c⟩ := r
  have a := measure p c
  exact ⟨by omega,by omega⟩

theorem Ray.keep (r : Ray top x y) (i) (tall : level x.2≤level (x.1 i)) :
    y.1 i=x.1 i := by
  obtain ⟨_,_,k,p,c⟩ := r
  exact (measure p c).2.2 i tall

theorem Ray.before (r : Ray top u y) (e : RealEdge n x u) (d : level x.2=level u.2+1) :
    Ray top x y := by
  obtain ⟨q,h,k,p,c⟩ := r
  exact ⟨q,h,k+1,Walk.cons e p,by omega⟩

theorem Ray.lower (r : Ray top u y) (d : level x.2=level u.2+1) : y≠x := by
  obtain ⟨_,_,k,_,c⟩ := r
  intro e
  rw [e] at c
  omega

theorem Ray.branch (r : Ray top u y) (s : Ray top v y)
    (e : RealEdge n x u) (f : RealEdge n x v)
    (du : level x.2=level u.2+1) (dv : level x.2=level v.2+1) :
    u.2=v.2 := by
  obtain ⟨i,a⟩ := e.2.2.2.2
  have moved := (slide e a).1
  have at_end := (r.keep i (by rw [moved];omega)).trans moved
  apply Classical.byContradiction
  intro ne
  have old : v.1 i=u.2 := by rw [f.2.2.2.1];simp [scatter,a,ne]
  have remain := (s.keep i (by rw [old];omega)).trans old
  rw [at_end] at remain
  rw [remain] at du
  omega

def upAt (a : XY) : XY := (a.1-1,a.2)
def leftAt (a : XY) : XY := (a.1,a.2-1)
def RootRay (top : Bool) (x y : Normal n) := y=x ∧ (top=true → x.2=(2,2))
def After (top : Bool) (x : Normal n) (a : XY) (y : Normal n) :=
  RealEdge n x (Belt.next x a) ∧ Ray top (Belt.next x a) y

theorem up_level (x : XY) : level x=level (upAt x)+1 := by simp [level,upAt];omega
theorem left_level (x : XY) : level x=level (leftAt x)+1 := by simp [level,leftAt];omega

theorem ray_split (start : Quad x.2) :
    Ray top x y ↔ RootRay top x y ∨ After top x (upAt x.2) y ∨ After top x (leftAt x.2) y := by
  constructor
  · rintro ⟨endpt,finish,k,p,len⟩
    cases k with
    | zero => cases p;exact .inl ⟨rfl,finish⟩
    | succ k =>
      have back := reverse_path p
      cases back with
      | @snoc _ u z tail h =>
        have e := edge_rev h
        have w := reverse_path tail
        have low := level_upper tail
        have near := e.2.2.1
        have cut : level x.2=level u.2+1 := by
          unfold Adj at near
          unfold level at low len ⊢
          omega
        have rest : Ray top u y := ⟨endpt,finish,k,w,by omega⟩
        have first : u=Belt.next x u.2 := Prod.ext e.2.2.2.1 rfl
        have action : After top x u.2 y := by
          unfold After
          rw [←first]
          exact ⟨e,rest⟩
        right
        rcases near with ⟨row,_⟩|⟨col,_⟩
        · have a : u.2=leftAt x.2 := by
            unfold level at cut
            exact Prod.ext row.symm (by simp [leftAt];omega)
          exact .inr (a ▸ action)
        have a : u.2=upAt x.2 := by
          unfold level at cut
          exact Prod.ext (by simp [upAt];omega) col.symm
        exact .inl (a ▸ action)
  rintro (⟨rfl,h⟩|⟨e,r⟩|⟨e,r⟩)
  · exact ⟨start,h,0,.root,by simp⟩
  · exact r.before e (up_level _)
  exact r.before e (left_level _)

#print axioms ray_split
#print axioms Ray.branch
end Geo.Basin.Tiny
