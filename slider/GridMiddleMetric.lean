-- SPDX-License-Identifier: MIT
import GridMiddlePath

/-!
低费用补全图直径。若重复数至少二，原来的两张端点表
依然以完整维数为距离。重复数一时最小维度已经可能断开。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {q r d m : Nat}

theorem opposite (m : Nat) : distance (zeros m) (ones m)=m := total_one m

theorem low_diameter (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (far : 2≤d) :
    let o := offer f hd
    (∀ A B, o.fill A → o.fill B → Exact o.rule A o.K → Exact o.rule B o.K →
      ∃ k, k≤width q d ∧ Edits o o.K A B k) ∧
    Edits o o.K o.left o.right (width q d) ∧
    ∀ L k, Edits o L o.left o.right k → width q d≤k := by
  intro o
  refine ⟨?_,?_,?_⟩
  · intro A B a b l m
    obtain ⟨k,lim,_,p,_⟩ := isometric f hq hd far a b l m
    exact ⟨k,lim,p⟩
  · have low (b : Bool) : ¬Failed f hd (fun _ => b) :=
      fun h => (no_witness f hd _).mp h ⟨_,end_free f hq hd b⟩
    have edge := path f hq hd far (low false) (low true)
    rw [show distance (fun _ : Fin (width q d) => false) (fun _ => true)=width q d
      from opposite _] at edge
    exact (endpoints f hd).1.symm ▸ (endpoints f hd).2.symm ▸ edge
  intro L k p
  have gap := lower f hd p _ _ (endpoints f hd).1.symm (endpoints f hd).2.symm
  rw [opposite] at gap
  exact gap

#print axioms low_diameter

namespace Small

def reject : Statement 1 (Fin 0) := .lit false
theorem once : 1≤1 := Nat.le_refl 1

variable {r : Nat} (f : Statement 1 (Fin r)) 

theorem one_bad (no : ∀ x, NoAnswer f x) (w : Code 1 1) (edge : distance (zeros _) w=1) :
    Failed f once w := by
  have e : w ⟨1,by decide⟩= !(w ⟨0,by decide⟩) := by
    change (false != w ⟨0,by decide⟩).toNat +
      ((false != w ⟨1,by decide⟩).toNat+0)=1 at edge
    cases a : w ⟨0,by decide⟩ <;> cases b : w ⟨1,by decide⟩ <;>
      rw [a,b] at edge <;> first | rfl | contradiction
  refine ⟨(test once w).mpr ?_,?_⟩
  · constructor
    · intro i
      have eq : i=⟨0,by decide⟩ := Fin.ext (by have r : i.val<1 := i.isLt; omega)
      rw [eq]
      rfl
    intro i
    have eq : i=⟨0,by decide⟩ := Fin.ext (by have r : i.val<1 := i.isLt; omega)
    rw [eq]
    exact e
  exact no _

theorem impossible (no : ∀ x, NoAnswer f x) (L : Nat)
    (path : Offer.Track (offer f once) L (plate f once (zeros _))
      (plate f once (ones _))) :
    (offer f once).K+2≤L := by
  by_cases high : (offer f once).K+2≤L
  · exact high
  have finish := path.propagate (fun A => A=plate f once (zeros _)) rfl
  have same : plate f once (ones _)=plate f once (zeros _) := by
    apply finish
    intro A B a _ edge b cheap
    obtain ⟨w,rfl⟩ := (output f once).2.2.onto B b
    rw [a] at edge
    have fail := one_bad f no w ((adjacent f once _ _).mp edge)
    exact (high (((price f once once _).2.mpr fail).threshold.mp cheap)).elim
  have xy := (output f once).2.2.one _ _ same
  exact False.elim ((show true≠false by decide) (congrFun xy ⟨0,by decide⟩))

theorem necessary (no : ∀ x, NoAnswer f x) (L : Nat) :
    Offer.Track (offer f once) L (offer f once).left (offer f once).right ↔
      (offer f once).K+2≤L := by
  rw [(endpoints f once).1,(endpoints f once).2]
  refine ⟨impossible f no L,?_⟩
  intro lim
  let w := center 1 (zeros 1)
  have cube := (output f once).2.2
  have cheap (u : Code 1 1) : Within (offer f once).rule (plate f once u) L := by
    rcases all_prices f once once _ (cube.ok u) with p|p
    · exact p.1.mono (Nat.le_trans (Nat.le_add_right _ 2) lim)
    exact p.1.mono lim
  have a : distance (zeros _) w=1 :=
    (Valley.commute _ _).trans (central 1 (zeros 1) false)
  have b : distance w (ones _)=1 := central 1 (zeros 1) true
  exact .next (.next (.start (cube.ok _) (cheap _)) ((adjacent f once _ _).mpr a)
    (cube.ok _) (cheap _)) ((adjacent f once _ _).mpr b) (cube.ok _) (cheap _)

theorem example_no (x : Bits 1) : NoAnswer reject x := by
  rintro ⟨_,bad⟩
  cases bad

#print axioms one_bad
#print axioms impossible
#print axioms necessary
#print axioms example_no

end Small
end Grid.Duo.Middle
