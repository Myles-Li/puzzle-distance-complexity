-- SPDX-License-Identifier: MIT
import Solo
import GridKit

/-!
给定被标记管的两个交口编号，自动在第一交口的邻边内部放置开关。
零位期望第一交口被选，一位期望第二交口被选。空间朝向与逻辑取值分开。
-/
namespace Grid
open Coarse Physical

structure Tag where
  first : Nat
  second : Nat
  bit : Bool

def Tag.post (tag : Tag) (a : Drawing) (b : Scale) (j : Nat) : Post :=
  ⟨choose a j tag.first tag.second,12*b.R+2,label a j tag.first tag.bit⟩

def signals (a : Drawing) (b : Scale) (tags : Nat → Option Tag) (j : Nat) :=
  (tags j).map (fun tag => tag.post a b j)

theorem Tag.wanted (tag : Tag) (a : Drawing) (b : Scale) (j : Nat) :
    (tag.post a b j).Wanted = if tag.bit then tag.second else tag.first :=
  solo_label a _ _ _ _

variable {k : Kit} {tags : Nat → Option Tag}

structure Marked (k : Kit) (tags : Nat → Option Tag) : Prop where
  code : k.post = signals k.drawing k.size tags
  ends : ∀ j t, tags j = some t → j ∈ k.rest ∧ Ends k.drawing k.g j t.first t.second

theorem Marked.marks (m : Marked k tags) (frame : Frame k.drawing k.plan k.size)
    (actual : Actual k.drawing) :
    ∀ j u, k.post j = some u → j ∈ k.rest ∧ Divides k.drawing j u.cut ∧
      u.atStep = 12*k.size.R+2 ∧ 0 < across u.cut.axis u.cut.low := by
  intro j u hu
  rw [m.code,signals] at hu
  cases h : tags j with
  | none => simp [h] at hu
  | some tag =>
    simp [h] at hu
    subst u
    obtain ⟨normal,pair⟩ := m.ends _ _ h
    exact ⟨normal,solo_divides frame.drawing actual pair,rfl,
      solo_positive frame.drawing pair⟩

theorem Marked.desired (m : Marked k tags) {j : Nat} {tag : Tag} (h : tags j = some tag) :
    ∃ u, k.post j = some u ∧ u.Wanted = if tag.bit then tag.second else tag.first :=
  ⟨tag.post _ k.size _,by rw [m.code,signals,h]; rfl,tag.wanted _ _ _⟩

#print axioms Marked.marks
#print axioms Marked.desired

end Grid
