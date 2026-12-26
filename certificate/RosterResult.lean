-- SPDX-License-Identifier: MIT
-- 单牌表数量下界。坐标是从一开始的（行，列），位移方向按数字牌而非空格计。
import RosterSum
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Roster
open Wind Drift
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n k r m L : Nat} {a b c t p q : XY} {x y : Normal n}

-- 复核定理 6 的构造性细节。原模式逐项保留，之后恰列出一次所有单牌表。
theorem additions {b : Nat} {gs : List (Offer n)} {B : Full (Number n) → Nat}
    (big : 2≤n) (good : Usable gs b B) (hb : 1≤b) :
    let js := rebuild (gs.map normalize) B
    js.map Group.labels=gs.map Offer.pattern++(labels n).map (fun i => [i]) ∧
    (∀ j,j∈js → j.labels.length≤b ∧ Distinct j.labels) ∧
    (∀ a,total (js.map (fun j => OptimalSearch.charge j a))=2*B a) ∧
    ∀ x d,Walk (RealEdge n) x d (rowGoal n) →
      2*tot (signed x) gs ≤ (total (js.map (Drift.bill x)):Int) := by
  have ok := normalize_ready big good
  refine ⟨?_,Drift.width ok hb,assigned ok,?_⟩
  · simp only [rebuild,List.map_append,List.map_map]
    rfl
  intro x d path
  rw [←identical good]
  exact (domination ok hb (Axis.paid_walk path b 0)).2

-- 明确的有符号单牌例子。任何非负四方向价格若要追平该值，即使可先与 M 取大，
-- 其额外模式的不同种类数也至少为 n² - 35n + 3。新增同一张表的多个副本无助于规避此界。
theorem necessary (big : 3≤n) :
    let k := 2*((n-1)/2)
    let x := board n k
    ∃ E : List (Number n), Ends k E ∧ Filled n x ∧
      (∃ d,Walk (RealEdge n) x d (rowGoal n)) ∧
      score n x=k*(2*(n-1)) ∧
      Usable (E.map (offer k)) 1 (fun _ => k) ∧
      ((k*(score n x+1):Nat):Int)≤tot (signed x) (E.map (offer k)) ∧
      ∀ (gs : List (GroupD n)) (W : List (Number n)) (L : Nat),
        0<L → Paid gs 1 L Wind.flat → Uses gs E W → Catches n k L E gs →
        n*n+3≤W.length+35*n := by
  let k := 2*((n-1)/2)
  have pos : 0<k := by dsimp only [k];omega
  have fit : k<n := by dsimp only [k];omega
  have many : n≤k+2 := by dsimp only [k];omega
  obtain ⟨E,ends⟩ := choose_ends fit
  obtain ⟨solid,d,solve⟩ := solvable ((n-1)/2) fit
  have exactM := md_exact ends fit solve
  refine ⟨E,ends,solid,⟨d,solve⟩,exactM,admissible ends,?_,?_⟩
  · dsimp only
    rw [exactM]
    exact high (by omega) fit ends solve
  intro gs W L scale paid uses enough
  have cap := lower (by omega) fit pos ends solve paid scale uses enough
  have bound := Nat.mul_le_mul_right (n-1) many
  rw [Nat.add_mul] at bound
  have growth : n*(n-1)+n=n*n := by
    conv => lhs; arg 2; rw [←Nat.mul_one n]
    rw [←Nat.mul_add,show n-1+1=n by omega]
  omega

#print axioms additions
#print axioms necessary
end Geo.Roster
