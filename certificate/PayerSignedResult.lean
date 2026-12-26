-- SPDX-License-Identifier: MIT
-- 一次性导出允许任意有限方向价的下界，以及确定跨界位后同一盘上的单牌精确性。
import PayerSignedGeneral
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Drift
open Wind Axis
set_option maxHeartbeats 1200000
variable {n b r L : Nat} {x : Normal n}
  {gs : List (Offer n)} {B : Full (Number n) → Nat}

theorem identical (ok : Usable gs b B) (x : Normal n) :
    tot (signed x) (gs.map normalize)=tot (signed x) gs := by
  rw [mapped]
  apply replace
  intro g h
  obtain ⟨y,w,p⟩ := (ok.1 g h).2.2
  by_cases has : ∃ a, Least x g a
  · obtain ⟨a,best⟩ := has
    exact (signed_spec ((regular p).mpr best)).trans (signed_spec best).symm
  have no : ¬ ∃ a, Least x (normalize g) a := by
    rintro ⟨a,best⟩
    exact has ⟨a,(regular p).mp best⟩
  unfold signed
  rw [dif_neg has,dif_neg no]

def General (n b r L : Nat) (S : Normal n) :=
  ∀ menu : Menu n,(∀ x,Usable (menu x) b (fun _ => L)) →
    primary n L menu S=L*score n S ∧
    Forced n (multiplicity (n/256)) L (score n S+2) S (primary n L menu) ∧
    (2≤b → ∀ (sel : Column n) (guard : Picks n),
      (∀ x d,Usable (sel x d) b (fun a => if a.2=d then L else 0)) →
      (∀ x d,(guard x d).length≤r) →
      togetherH n L menu sel guard S=L*score n S ∧
      Forced n (multiplicity (n/256)) L (score n S+2) S (togetherH n L menu sel guard))

theorem widen {S : Normal n} (big : 2≤n) (holds : Holds n b r L S) :
    General n b r L S := by
  intro menu pay
  let clean : Menu n := fun x => (menu x).map normalize
  have same : primary n L clean=primary n L menu := by
    funext x
    simp only [primary,clean,identical (pay x)]
  obtain ⟨first,hard,more⟩ := holds clean (fun x => normalize_ready big (pay x))
  rw [same] at first hard
  refine ⟨first,hard,?_⟩
  intro hb sel guard localPay small
  let sub : Column n := fun x d => (sel x d).map normalize
  have sides : togetherH n L clean sub guard=togetherH n L menu sel guard := by
    funext x
    simp only [togetherH,same,secondary,sub,identical (localPay x true),identical (localPay x false)]
  rw [←sides]
  exact more hb sub guard (fun x d => normalize_ready big (localPay x d)) small

theorem boundary (big : 512≤n) :
    let q := n/256
    ∃ (S : Normal n) (p : Number n),
      (rowGoal n).1 p=Comb.corner n 0 0 ∧
      Family n (Comb.capacity n q) (multiplicity q) (depth q) S ∧
      Cut.Sharp n (Cut.wall n) p S ∧
      Cut.Stops n S (score n S+2) (Cut.sum n (Cut.wall n) p) ∧
      ∀ b r,1≤b → b<Comb.slots n q → r<Comb.capacity n q →
        jointAll n b r S=score n S ∧
        Forced n (multiplicity q) 1 (score n S+2) S (jointAll n b r) ∧
        ∀ L,0<L → General n b r L S := by
  obtain ⟨S,p,home,base,high,stop,main⟩ := negative big
  refine ⟨S,p,home,base,high,stop,?_⟩
  intro b r hb small narrow
  obtain ⟨weak,hard,all⟩ := main b r hb small narrow
  exact ⟨weak,hard,fun L hL => widen (by omega) (all L hL)⟩

#print axioms identical
#print axioms widen
#print axioms boundary
end Geo.Drift
