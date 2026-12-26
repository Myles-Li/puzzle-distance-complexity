-- SPDX-License-Identifier: MIT
-- 行段、列段和向左绕过中间区域的三段连接。
import PayerArc
open ClearRows
namespace Geo.Comb
namespace Arc
variable {x y z t s : Int} {v : XY}

def axis (vert : Bool) (x y : Int) : XY := if vert then (y,x) else (x,y)
def along (x y : Int) (i : Nat) := if x≤y then x+i else x-i
def between (x y z : Int) := (x≤z ∧ z≤y) ∨ (y≤z ∧ z≤x)

def segment (vert : Bool) (x y z : Int) : Arc (axis vert x z) (axis vert y z) where
  count := (x-y).natAbs+1
  point i := axis vert (along x y i) z
  positive := Nat.succ_pos _
  start := by simp [along]
  stop := by
    have eq : along x y ((x-y).natAbs+1-1)=y := by unfold along;split <;> omega
    exact congrArg (fun r => axis vert r z) eq
  simple := by
    intro i j _ _ h
    have e : along x y i=along x y j := by cases vert <;> simpa [axis] using h
    unfold along at e
    split at e <;> omega
  link := by
    intro i _
    cases vert <;> simp only [Adj,axis,along,if_false,if_true,Bool.false_eq_true,true_and] <;>
      split <;> omega

def horiz (x y z : Int) : Arc (x,z) (y,z) := segment false x y z
def vert (x y z : Int) : Arc (z,x) (z,y) := segment true x y z

theorem along_iff : (∃ i : Nat, i<(x-y).natAbs+1 ∧ along x y i=t) ↔ between x y t := by
  unfold between along
  constructor
  · rintro ⟨i,hi,h⟩
    split at h <;> omega
  intro h
  exact ⟨(x-t).natAbs,by omega,by split <;> omega⟩

theorem has_h : (horiz x y z).Has v ↔ between x y v.1 ∧ v.2=z := by
  obtain ⟨a,b⟩ := v
  simp only [Has,horiz,segment,axis,if_false,Bool.false_eq_true,Prod.mk.injEq]
  rw [← along_iff]
  exact ⟨fun ⟨i,hi,e,d⟩ => ⟨⟨_,hi,e⟩,d.symm⟩,fun ⟨⟨i,hi,e⟩,d⟩ => ⟨_,hi,e,d.symm⟩⟩

theorem has_v : (vert x y z).Has v ↔ between x y v.2 ∧ v.1=z := by
  obtain ⟨a,b⟩ := v
  simp only [Has,vert,segment,axis,if_true,Prod.mk.injEq]
  rw [← along_iff]
  exact ⟨fun ⟨i,hi,d,e⟩ => ⟨⟨_,hi,e⟩,d.symm⟩,fun ⟨⟨i,hi,e⟩,d⟩ => ⟨_,hi,d.symm,e⟩⟩

-- 在 (x,s) 和 (x,t) 间向左绕到 y 列，允许 s 与 t 为任一顺序。
def detour (x y s t : Int) (less : y<x) (ne : s≠t) : Arc (x,s) (x,t) := by
  let a := horiz x (y+1) s
  let b := vert s t y
  let c := horiz (y+1) x t
  have ab : a.Apart b := by
    intro p l r
    simp only [a,b,has_h,has_v,between] at l r
    omega
  let u := a.cat b (by simp [Adj]) ab
  have off : u.Apart c := by
    intro p l r
    simp only [u,a,b,c,has_cat,has_h,has_v,between] at l r
    omega
  exact u.cat c (by simp [Adj]) off

theorem detour_has (less : y<x) (ne : s≠t) (mem : (detour x y s t less ne).Has v) :
    y≤v.1 ∧ v.1≤x ∧ between s t v.2 ∧ (v.1=y ∨ v.2=s ∨ v.2=t) := by
  simp only [detour,has_cat,has_h,has_v,between] at mem
  unfold between
  omega

#print axioms segment
#print axioms has_h
#print axioms has_v
#print axioms detour
#print axioms detour_has
end Arc
end Geo.Comb
