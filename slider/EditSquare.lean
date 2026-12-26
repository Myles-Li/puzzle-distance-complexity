-- SPDX-License-Identifier: MIT
import EditDistance

/-! 二维面的两条对角线。从任一对角线可唯一恢复另一对角线。 -/
namespace Grid.Duo.Middle.Edition
open Physical PuzzleLogic SwitchCost
variable {q d : Nat} {u v w x y : Code q d}

def Common (u v w : Code q d) := distance u w=1 ∧ distance w v=1
def Across (u v x y : Code q d) :=
  distance u v=2 ∧ distance x y=2 ∧ Common u v x ∧ Common u v y

theorem Across.other (a : Across u v x y) : Across x y u v := by
  obtain ⟨p,t,⟨r,s⟩,⟨h,k⟩⟩ := a
  exact ⟨t,p,⟨(Valley.commute x u).trans r,h⟩,s,(Valley.commute v y).trans k⟩

theorem side (p : distance u v=2) (a : Common u v x) :
    ∃ i, u i≠v i ∧ x=flipBit i u := by
  have n : u≠x := fun e => by have t := a.1; rw [e,ham_refl] at t; omega
  obtain ⟨i,diff⟩ := differing n
  have e : flipBit i u=x := ham_zero.mp (by
    have hi := closer i diff
    have eq := a.1
    omega)
  refine ⟨i,?_,e.symm⟩
  intro same
  have t := closer i (show x i≠v i from fun z => diff (same.trans z.symm))
  have low := a.2
  rw [low,←e,flip_twice] at t
  omega

theorem opposite_exists (p : distance u v=2) : ∃ x y, Across u v x y := by
  obtain ⟨i,j,a,b,ne⟩ := two_edits (Nat.le_of_eq p.symm)
  have ij : i≠j := fun e => ne (congrArg (fun t => flipBit t u) e)
  have r := closer i a
  have s := closer j b
  refine ⟨_,_,p,?_,⟨flip_cost i u,by omega⟩,flip_cost j u,by omega⟩
  have h := flip_iso i (flipBit i u) (flipBit j u)
  rw [flip_twice,flip_swap,two_changes p ij a b,p] at h
  exact h.symm

theorem opposite_only (a : Across u v x y) (b : Common u v w) : w=x ∨ w=y := by
  obtain ⟨p,t,j,k⟩ := a
  obtain ⟨l,h,rfl⟩ := side p b
  obtain ⟨i,f,rfl⟩ := side p j
  obtain ⟨m,g,rfl⟩ := side p k
  have ne : i≠m := by intro eq; subst m; rw [ham_refl] at t; omega
  by_cases first : l=i
  · exact .inl (first ▸ rfl)
  by_cases second : l=m
  · exact .inr (second ▸ rfl)
  rw [←two_changes p ne f g,flipBit,if_neg second,flipBit,if_neg first] at h
  exact (h rfl).elim

theorem opposite_unique (a : Across u v x y) {s t : Code q d} (b : Across u v s t) :
    (s=x ∧ t=y) ∨ (s=y ∧ t=x) := by
  have diff : s≠t := fun h => by have p := b.2.1; rw [h,ham_refl] at p; omega
  rcases opposite_only a b.2.2.1 with h|h <;> rcases opposite_only a b.2.2.2 with g|g
  · exact (diff (h.trans g.symm)).elim
  · exact .inl ⟨h,g⟩
  · exact .inr ⟨h,g⟩
  exact (diff (h.trans g.symm)).elim

#print axioms opposite_exists
#print axioms opposite_only
#print axioms opposite_unique

end Grid.Duo.Middle.Edition
