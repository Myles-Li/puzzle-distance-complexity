-- SPDX-License-Identifier: MIT
-- 从布好线的实格单元表计数到真实滑步表。制表阶段的枚举与拼圈另计。
import CompileCost

namespace Upper.Network.Dual
open TileCharge Units
open Physical (RootPlan RootStatic Pos Board Walk BothEnds sideStep corner0 emb)
variable {a : Dual} {d : RootPlan} {i : Bool} {vs : List Nat} {n : Nat} {β : Pos n} {B : Board n}

def measured (a : Dual) (d : RootPlan) (i : Bool) (vs : List Nat) (β : Pos n) :=
  Effort.drive (Unit.dot corner0) (a.netOf d i vs) β

theorem measured_eq (a : Dual) (d : RootPlan) (i : Bool) (vs : List Nat) (β : Pos n) :
    (a.measured d i vs β).out = a.emit d i vs β := Effort.drive_eq _ _ _

theorem measured_bound (st : RootStatic d β B) (cover : Complete d)
    (tree : Junction.Tree d.g (d.remaining i) vs) (aok : a.Static d i vs n) :
    let z := a.measured d i vs β
    z.cost ≤ 60*((n*n+1)*(n*n+1)*(n*n+1)) ∧ Walk β B β z.out id β ∧
    z.out.length = d.cost i vs ∧ z.out.length + 2 + 2*d.marks.length ≤ 2*(n*n) ∧
    BothEnds β z.out i ∧ sideStep (!i) ∉ (β::z.out).map emb := by
  obtain ⟨_,pack,mem,reach,_,_⟩ := prepared st cover tree aok
  obtain ⟨size,tight⟩ := area st cover tree aok
  have bound := Effort.drive_bound pack mem (by rw [st.home] at reach; exact reach) β
  have cmp := Nat.le_trans (Nat.le_trans bound (Effort.price_mono size)) (Effort.price_cubic _)
  obtain ⟨run,len,ends,avoid⟩ := emit_ok st cover tree aok
  simp only [measured_eq]
  exact ⟨cmp,run,len,len.symm ▸ tight,ends,avoid⟩

#print axioms measured_eq
#print axioms measured_bound
end Upper.Network.Dual

namespace Upper.Forge.Factory
open Grid Physical Network
variable {r : Kit} {n : Nat} {i : Bool} {vs : List Nat} {β : Pos n}

def measured (a : Factory r) (i : Bool) (vs : List Nat) (β : Pos n) :=
  (a.machine i vs).measured a.kit.plan i vs β

theorem measured_eq (a : Factory r) (i : Bool) (vs : List Nat) (β : Pos n) :
    (a.measured i vs β).out = a.emit i vs β := Dual.measured_eq _ _ _ _ _

theorem measured_bound (a : Factory r) (h : Spec r n) (names : Named r)
    (alternates : Alternating r) (home : emb β = corner0)
    (tree : Junction.Tree r.g (r.plan.remaining i) vs) :
    let z := a.measured i vs β
    z.cost ≤ 60*((n*n+1)*(n*n+1)*(n*n+1)) ∧ Walk β (a.kit.raw.paint β) β z.out id β ∧
    z.out.length = a.kit.plan.cost i vs ∧
    z.out.length + 2 + 2*a.kit.plan.marks.length ≤ 2*(n*n) ∧
    BothEnds β z.out i ∧ sideStep (!i) ∉ (β::z.out).map emb :=
  Dual.measured_bound ((a.ready h).static home) a.kit.raw.cover tree
    ((a.assembled h names alternates tree).static (a.ready h) (a.spec h) tree)

#print axioms measured_eq
#print axioms measured_bound
end Upper.Forge.Factory
