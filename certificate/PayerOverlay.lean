-- SPDX-License-Identifier: MIT
-- 所有叠加项和费率都可逐盘改变。整体与逐轴图案可同时使用，逐轴还可取最小点覆盖线性冲突和双读序逆序。
import PayerJoint
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.AStar.Early
namespace Geo.Axis
variable {n q b L k : Nat} {S x : Normal n}

abbrev Choices (n : Nat) := Normal n → Bool → List (Group (Number n))

noncomputable def overlay (n L : Nat) (plan : Plans n) (pick : Choices n) (x : Normal n) :=
  max (estimate n L plan x) (jointScore n L (labels n) (rowGoal n) pick x)

theorem global_reinforced (hb : 1≤b) : Reinforced n b 1 (globalDB n b) := by
  refine ⟨?_,fun x k ok _ => by rw [Nat.one_mul];exact minimum_le ok⟩
  intro x _ e
  have p : Walk (RealEdge n) x 1 (rowGoal n) := .snoc .root e
  have ok := budget_path p b
  have eq := score_positive x e
  rw [← eq] at ok
  exact (match_score hb ok).trans eq

theorem overlay_reinforced (hb : 2≤b) (plan : Plans n) (pick : Choices n)
    (pay : ∀ x, Allocated (plan x) b L) (side : ∀ x v, AxisPrice (pick x v) v b L) :
    Reinforced n b L (overlay n L plan pick) := by
  have first := (Supported.groups (estimate_ok plan pay (fun _ _ _ => trivial))).reinforced
  have last (x k) (ok : Budget n b x k) :
      jointScore n L (labels n) (rowGoal n) pick x ≤ L*k :=
    Nat.le_trans (jointScore_bound (clean_labels n) hb pick side ok)
      (Nat.mul_le_mul_left L (minimum_le ok))
  refine ⟨?_,fun x k ok le => Nat.max_le.mpr ⟨first.2 x k ok le,last x k ok⟩⟩
  intro x diff e
  have p : Walk (RealEdge n) x 1 (rowGoal n) := .snoc .root e
  have cap := last x 1 (budget_path p b)
  rw [Nat.mul_one] at cap
  rw [overlay,first.1 _ diff e,Nat.max_eq_left cap]

theorem Album.overlay_eq (h : Album n q k S) (hb : 2≤b) (small : b<k)
    (plan : Plans n) (pick : Choices n)
    (pay : ∀ x, Allocated (plan x) b L) (side : ∀ x v, AxisPrice (pick x v) v b L) :
    overlay n L plan pick S=L*score n S := by
  have opt := h.2.1.1
  have ok := budget_path opt b
  obtain ⟨w,len,sub,inv⟩ := min_budget ok
  have eq := h.start small (by omega)
  have size : w.length=score n S := len.trans eq
  have upper := (overlay_reinforced hb plan pick pay side).2 S (score n S)
    ⟨w,size,sub,inv⟩ (Nat.le_refl _)
  exact Nat.le_antisymm upper (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))

theorem superposition (big : 512≤n) :
    let q := n/256
    ∃ S, Family n (Comb.capacity n q) (multiplicity q) (depth q) S ∧
      Album n q (Comb.slots n q) S ∧
      ∀ b,35*b<n*n →
        (1≤b → globalDB n b S=score n S ∧
          Forced n (multiplicity q) 1 (score n S+2) S (globalDB n b)) ∧
        ∀ L, 0<L →
          (∀ H,Reinforced n b L H → Forced n (multiplicity q) L (score n S+2) S H) ∧
          (2≤b → ∀ (plan : Plans n) (pick : Choices n),
            (∀ x,Allocated (plan x) b L) → (∀ x v,AxisPrice (pick x v) v b L) →
            overlay n L plan pick S=L*score n S ∧
            Forced n (multiplicity q) L (score n S+2) S (overlay n L plan pick)) := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  have low := (Comb.supply two fit).1
  obtain ⟨S,data,h⟩ := Comb.combined two fit
  refine ⟨S,data,h,?_⟩
  intro b small
  have room : b<Comb.slots n (n/256) := by omega
  refine ⟨fun hb => ⟨h.start room hb,h.force (global_reinforced hb) (by decide) room⟩,?_⟩
  intro L pos
  refine ⟨fun _ ok => h.force ok pos room,?_⟩
  intro hb plan pick pay side
  exact ⟨h.overlay_eq hb room plan pick pay side,
    h.force (overlay_reinforced hb plan pick pay side) pos room⟩

#print axioms global_reinforced
#print axioms overlay_reinforced
#print axioms Album.overlay_eq
#print axioms superposition
end Geo.Axis
