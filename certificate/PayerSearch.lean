-- SPDX-License-Identifier: MIT
-- 一个统一起点同时对付所有小于 n²/35 的跟踪组，允许重叠、逐轴、动态分摊。
import PayerDynamic
import PayerSquare
open Parking OptimalSearch Belt.Reversed
namespace Geo.Axis
variable {n b L : Nat}

theorem quadratic_search (big : 512≤n) :
    let q := n/256
    let N := multiplicity q
    ∃ S, Family n (Comb.capacity n q) N (depth q) S ∧ Marked n q S ∧
      ∀ b L,35*b<n*n → 0<L → ∀ H, Eligible n b L H Unpaid →
        Forced n N L (score n S+2) S H := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  have low := (Comb.quadratic two fit).1
  have nn := Nat.mul_pos (show 0<n by omega) (show 0<n by omega)
  obtain ⟨gate⟩ := Comb.large two fit
  obtain ⟨S,data,marked⟩ := gate.marked two fit (by omega)
  refine ⟨S,data,marked,?_⟩
  intro b L small pos H ok
  exact many_forced data (positive _) (by omega) pos ok

theorem all_plans (big : 512≤n) :
    ∃ S, Exact (RealEdge n) S (rowGoal n) (score n S+2) ∧
      ∀ b L,35*b<n*n → 0<L → ∀ plan : Plans n,
        (∀ x,Allocated (plan x) b L) → (∀ x,∀ g∈plan x,Unpaid g) →
        Forced n (multiplicity (n/256)) L (score n S+2) S (estimate n L plan) := by
  obtain ⟨S,data,_,all⟩ := quadratic_search big
  exact ⟨S,data.2.1,fun b L small pos plan pay valid =>
    all b L small pos _ (estimate_ok plan pay valid)⟩

#print axioms quadratic_search
#print axioms all_plans
end Geo.Axis
