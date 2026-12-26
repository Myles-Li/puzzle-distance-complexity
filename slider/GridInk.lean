-- SPDX-License-Identifier: MIT
import GridMeet
import RootDirection
import Stair
import Corner

/-!
规范化输入。坐标、横纵格宽、放大后的切口与端头全由公式描述。
竖边可看成横边坐标对调。内部接缝允许离中线至多十二格。
-/
namespace Grid
open TileCharge Physical Coarse Upper
variable {a : Drawing} {d : RootPlan} {b : Scale}
variable {p q x y : Cell} {i : Bool} {j : Nat}

def ahead (i : Bool) (p : Cell) := if i then southOf p else eastOf p

def JunctionAt (a : Drawing) (p : Cell) := ∃ v, a.real v ∧ (a.fork v).pos = p

noncomputable def trim (a : Drawing) (d : RootPlan) (p : Cell) : Int :=
  @ite Int (JunctionAt a p) (Classical.propDecidable _) (4*(d.D:Int)) 0

theorem trim_yes (d : RootPlan) (h : JunctionAt a p) : trim a d p = 4*(d.D:Int) := by
  unfold trim
  rw [if_pos h]

theorem trim_ge (a : Drawing) (d : RootPlan) (p : Cell) : 0 ≤ trim a d p := by
  unfold trim
  split <;> omega

-- 起端或终端为四臂口时，自动截掉 4D 格。角落两支留出特殊叶块与端帽。
def Lane (a : Drawing) (d : RootPlan) (b : Scale) (i : Bool) (p x : Cell) :=
  b.row (along i p) + trim a d p ≤ along i x ∧
  along i x ≤ b.row (along i p) + b.L + 3 - trim a d (ahead i p) ∧
  b.row (across i p) ≤ across i x ∧ across i x ≤ b.row (across i p)+3 ∧
  (p = source → (d.tip i : Int)+2 ≤ along i x)

-- 仅远离端点的中段可以绕行或错位。这里包括开关、两叶和余数调节。
def Splice (b : Scale) (i : Bool) (p x : Cell) :=
  b.row (along i p)+10*b.R ≤ along i x ∧
  along i x ≤ b.row (along i p)+b.L-5*b.R ∧ b.Line (across i p) (across i x)

def CapCell (d : RootPlan) (i : Bool) (x : Cell) :=
  ∃ m, m ∈ Corner.capMarks (d.tip i) i ∧ x ∈ m.labels

inductive Ink (a : Drawing) (d : RootPlan) (b : Scale) : Cell → Cell → Cell → Prop
  | line {i p x} : Lane a d b i p x → Ink a d b p (ahead i p) x
  | joint {i p x} : Splice b i p x → Ink a d b p (ahead i p) x
  | head {i x} : CapCell d i x → Ink a d b source (ahead i source) x
  | trunk {n x} : b.L = Stair.width (d.depth : Int) n →
      (Stair.bend d.depth n).Occ x → Ink a d b source elbow x

def Printed (a : Drawing) (d : RootPlan) (b : Scale) (x : Cell) (j : Nat) :=
  ∃ p q, a.At p q j ∧ Ink a d b p q x

def inCorner (b : Scale) (x : Cell) : Bool := decide ((MD corner0 x : Int) ≤ 8*b.R)

-- 后续接口只要求管内占位从实际布线生成，留空面和接入下界都在此之后证明。
structure Print (a : Drawing) (d : RootPlan) (b : Scale) : Prop where
  drawing : Valid a d.P d.Q d.g
  bias : d.bias ≤ 1
  distinct : Junction.distinct d.ids
  room : (d.allowance : Int)+100 ≤ b.R
  ink : ∀ x j, d.tube x = some j → Printed a d b x j
  corner : d.corner = inCorner b

theorem Print.width (pr : Print a d b) : (d.depth : Int) + 100 ≤ b.R := by
  have r := pr.room
  unfold RootPlan.allowance at r
  unfold RootPlan.depth
  omega

theorem Print.tip_bound (pr : Print a d b) (i : Bool) : (d.tip i : Int)+100 ≤ b.R := by
  have r := pr.room
  have b := pr.bias
  have := d.large
  unfold RootPlan.allowance at r
  unfold RootPlan.tip
  split <;> omega

theorem Print.different (pr : Print a d b) (i : Bool) : d.P ≠ d.Q i ∧ d.Q i ≠ d.Q (!i) := by
  have dp := pr.distinct
  simp only [RootPlan.ids,Junction.distinct,List.mem_cons,not_or] at dp
  cases i <;> simp only [Bool.not_false,Bool.not_true] <;> omega

theorem Lane.fits (h : Lane a d b i p x) : b.Fits p (ahead i p) x := by
  have l := trim_ge a d p
  have r := trim_ge a d (ahead i p)
  cases i with
  | false =>
    simp [Lane,along,across,ahead] at h r
    exact Or.inl ⟨rfl,by unfold Scale.Range; omega,by unfold Scale.Line; omega⟩
  | true =>
    simp [Lane,along,across,ahead] at h r
    exact Or.inr (Or.inl ⟨rfl,by unfold Scale.Line; omega,by unfold Scale.Range; omega⟩)

theorem Splice.fits (h : Splice b i p x) : b.Fits p (ahead i p) x := by
  have l := b.thick
  cases i with
  | false =>
    simp [Splice,along,across] at h
    exact Or.inl ⟨rfl,by unfold Scale.Range; omega,h.2.2⟩
  | true =>
    simp [Splice,along,across] at h
    exact Or.inr (Or.inl ⟨rfl,h.2.2,by unfold Scale.Range; omega⟩)

def Relative (e : Int) (i : Bool) (x : Cell) (u v : Int) :=
  e+u ≤ along i x ∧ along i x ≤ e+u+1 ∧ v ≤ across i x ∧ across i x ≤ v+1

theorem stamp_rel (e : Int) (i : Bool) (x : Cell) (u v : Int) (l t : Bool) :
    x ∈ (Corner.stamp e i u v l t).labels ↔ Relative e i x u v := by
  rw [← Mark.cover]
  cases i <;> simp [Inside,Mark.rect,Corner.stamp_lo,Corner.loc,coord,along,across,Relative] <;> omega

theorem CapCell.hull (h : CapCell d i x) :
    (d.tip i : Int)-2 ≤ along i x ∧ along i x ≤ (d.tip i : Int)+3 ∧
    0 ≤ across i x ∧ across i x ≤ 5 := by
  obtain ⟨m,hm,hx⟩ := h
  simp [Corner.capMarks,Corner.leaves] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Corner.U,Corner.H,Corner.G,Corner.F,Corner.B,stamp_rel,Relative] at hx <;> omega

theorem Ink.fits (h : Ink a d b p q x) (pr : Print a d b) : b.Fits p q x := by
  cases h with
  | line h => exact h.fits
  | joint h => exact h.fits
  | @head i x cap =>
    have upper := pr.tip_bound i
    have wide := b.wide
    have loc := cap.hull
    cases i with
    | false =>
      simp [along,across] at loc
      exact Or.inl ⟨rfl,by simp [Scale.Range,source,Scale.row_zero]; omega,
        by simp [Scale.Line,source,Scale.row_zero]; omega⟩
    | true =>
      simp [along,across] at loc
      exact Or.inr (Or.inl ⟨rfl,by simp [Scale.Line,source,Scale.row_zero]; omega,
        by simp [Scale.Range,source,Scale.row_zero]; omega⟩)
  | trunk len occ =>
    have loc := Stair.bend_bound occ
    rw [← len] at loc
    exact Or.inr (Or.inr ⟨rfl,rfl,by simp [Scale.Range,Scale.row_zero]; omega,
      by simp [Scale.Range,Scale.row_zero]; omega,loc.2.2.1,loc.2.2.2.1⟩)

#print axioms Ink.fits

end Grid
