-- SPDX-License-Identifier: MIT
import FrameStart
import FrameScene
import RibbonTracking
import RibbonOutcome

/-! 从任意 AIG 到完整几何图形。交换层数由相邻交换排程决定，
    给出总边长的平方上界。此处不先验假定排程可布线。 -/
namespace RibbonLayout.Frame
open DirectedTRVB Bosboom Ribbon
variable {X C : Type} [DecidableEq X] [DecidableEq C]
variable (f : Formula X C) (xs : Enum X) (cs : Enum C) (root : X) (j₀ : C)

theorem supported :
    Bridge.Schedule (slots cs).seq.length (Bridge.columns (grid f xs cs)) := by
  have h := Bridge.schedule_of (aligns f xs cs).moves
  have sz : (top f xs cs).seq.length = (slots cs).seq.length := listSize f xs cs
  rwa [sz] at h

theorem sceneRows (live : Used f) (head : xs.seq.head?=some root) :
    Scene.Valid (drawing (axes f xs cs root j₀ live head) (grid f xs cs).length)
      (Bridge.columns (grid f xs cs)) (slots cs).seq.length := by
  have l : (Bridge.columns (grid f xs cs)).length=(grid f xs cs).length :=
    List.length_map _ _
  exact scene (u:=spec f xs cs root j₀) (by rw [l]; exact valid _ _) (supported f xs cs)

theorem swapCount :
    2*(grid f xs cs).length+(slots cs).seq.length ≤
      (slots cs).seq.length*(slots cs).seq.length := by
  have cut := (aligns f xs cs).bound
  have sz : (top f xs cs).seq.length = (slots cs).seq.length := listSize f xs cs
  rwa [sz] at cut

theorem topAt (z : Port C) :
    (top f xs cs).seq.get? (column f xs cs z)=some z := by
  obtain ⟨p,q,h⟩ := cut ((top f xs cs).every z)
  rw [column,(pos_split (top f xs cs).clean h).1,h,
    List.get?_append_right (Nat.le_refl _),Nat.sub_self]; rfl

theorem botAt (z : Port C) :
    (slots cs).seq.reverse.get? (lowerColumn cs z)=some z := by
  obtain ⟨p,q,h⟩ := cut ((slots cs).every z)
  have eq : lowerColumn cs z=q.length := by
    rw [lowerColumn,(pos_split (slots cs).clean h).1,h,List.length_append,List.length_cons]
    omega
  rw [eq,h,List.reverse_append,List.reverse_cons,List.append_assoc]
  have len := List.length_reverse q
  rw [List.get?_append_right (Nat.le_of_eq len),len,Nat.sub_self]; rfl

variable {I G : Type} [DecidableEq I] [DecidableEq G]
variable (d : AIG.Circuit I G) (is : Enum I) (gs : Enum G) (z : I)

theorem aigSchedule :
    Bridge.Schedule (AIG.ports is gs) (Bridge.columns (AIG.Frame.grid d is gs z)) := by
  rw [←aigColumns d is gs z]
  exact supported (AIG.formula d) (AIG.Frame.inputs is gs z) (AIG.constraints is gs)

theorem aigScene :
    Scene.Valid (aig d is gs z) (Bridge.columns (AIG.Frame.grid d is gs z))
      (AIG.ports is gs) := by
  have h := aigValid d is gs z
  have g := aigSchedule d is gs z
  rw [←aigColumns d is gs z] at g ⊢
  exact scene (u:=aigSpec d is gs z) (by rw [Bridge.columns,List.length_map]; exact h) g

theorem aigCount :
    let m := AIG.ports is gs
    2*(AIG.Frame.grid d is gs z).length+m≤m*m := by
  dsimp only
  rw [←aigColumns d is gs z]
  exact swapCount (AIG.formula d) (AIG.Frame.inputs is gs z) (AIG.constraints is gs)

theorem aigSide :
    AIG.Frame.side d is gs z ≤ 500+200*((AIG.ports is gs:Int)*(AIG.ports is gs:Int)) := by
  have h := aigCount d is gs z
  dsimp only at h
  rw [AIG.Frame.side,frameBound,H,←Int.ofNat_mul]
  omega

#print axioms sceneRows
#print axioms aigScene
#print axioms aigSide
end RibbonLayout.Frame
