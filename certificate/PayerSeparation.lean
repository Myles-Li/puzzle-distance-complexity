-- SPDX-License-Identifier: MIT
-- 两种计价规则在同一真实起盘上的严格分离，适用于每个 n≥512。
import PayerWindRate
import PayerCutResult
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Wind
open Axis
variable {n b r L : Nat} {S : Normal n} {H : Normal n → Nat}

theorem same (ok : Permitted n b r S (score n S)) (check : Checkable n b r L H)
    (base : L*score n S≤H S) : H S=L*score n S :=
  Nat.le_antisymm (check.2 S _ ok) base

def Universal (n b r L : Nat) (S : Normal n) :=
  ∀ plan : Plan n,(∀ x,Paid (plan x) b L flat) →
    priced n L plan S=L*score n S ∧
    Forced n (multiplicity (n/256)) L (score n S+2) S (priced n L plan) ∧
    (2≤b → ∀ (pick : Pick n) (guard : Picks n),
      (∀ x d,Paid (pick x d) b L (only d)) → (∀ x d,(guard x d).length≤r) →
      aggregate n L plan pick guard S=L*score n S ∧
      Forced n (multiplicity (n/256)) L (score n S+2) S (aggregate n L plan pick guard))

theorem separation (big : 512≤n) :
    let q := n/256
    ∃ (S : Normal n) (p : Number n),
      (rowGoal n).1 p=Comb.corner n 0 0 ∧
      Family n (Comb.capacity n q) (multiplicity q) (depth q) S ∧
      Panels n q (Comb.slots n q) (Comb.capacity n q) S ∧
      Cut.Sharp n (Cut.wall n) p S ∧
      ∀ b r,b<Comb.slots n q → r<Comb.capacity n q →
        jointAll n b r S=score n S ∧
        Forced n (multiplicity q) 1 (score n S+2) S (jointAll n b r) ∧
        ∀ L,0<L → Universal n b r L S := by
  obtain ⟨S,p,home,base,panels,high,main⟩ := Cut.divide big
  refine ⟨S,p,home,base,panels,high,?_⟩
  intro b r small narrow
  obtain ⟨weak,force⟩ := main b r small narrow
  refine ⟨weak,force 1 (by decide) _ (joint_check n b r),?_⟩
  intro L pos plan paid
  have ok := panels.start small narrow
  have raw := priced_check r plan paid
  refine ⟨same ok raw (Nat.le_max_left _ _),force L pos _ raw,?_⟩
  intro hb pick guard side size
  have more := aggregate_check hb plan pick guard paid side size
  exact ⟨same ok more (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),force L pos _ more⟩

theorem quadratic (big : 512≤n) :
    ∃ (S : Normal n) (p : Number n),
      Exact (RealEdge n) S (rowGoal n) (score n S+2) ∧ Cut.Sharp n (Cut.wall n) p S ∧
      ∀ b,35*b<n*n → jointAll n b b S=score n S ∧ ∀ L,0<L → Universal n b b L S := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  obtain ⟨low,cmp⟩ := Comb.supply two fit
  obtain ⟨S,p,_,base,_,strong,main⟩ := separation big
  refine ⟨S,p,base.2.1,strong,?_⟩
  intro b little
  obtain ⟨weak,_,force⟩ := main b b (by omega) (by omega)
  exact ⟨weak,force⟩

#print axioms separation
#print axioms quadratic
end Geo.Wind
