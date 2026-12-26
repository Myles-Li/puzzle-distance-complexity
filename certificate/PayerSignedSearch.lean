-- SPDX-License-Identifier: MIT
-- 给所有方向分配允许负值的价格后，保持同一物理起盘和同一个指数展开下界。
import PayerSignedBound
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Drift
open Axis
set_option maxHeartbeats 1200000
variable {n b r L : Nat} {x : Normal n}

abbrev Menu (n : Nat) := Normal n → List (Offer n)
abbrev Column (n : Nat) := Normal n → Bool → List (Offer n)
noncomputable def primary (n L : Nat) (menu : Menu n) (x : Normal n) :=
  max (L*score n x) (Wind.tot (signed x) (menu x)).toNat
noncomputable def secondary (n L : Nat) (x : Normal n) (d : Bool)
    (sel : Column n) (guard : Picks n) :=
  max (eachSide n L x d (fun _ _ => []) guard) (Wind.tot (signed x) (sel x d)).toNat
noncomputable def togetherH (n L : Nat) (menu : Menu n) (sel : Column n) (guard : Picks n)
    (x : Normal n) :=
  max (primary n L menu x) (secondary n L x true sel guard+secondary n L x false sel guard)

theorem simple (r : Nat) (hb : 1≤b) (menu : Menu n)
    (allow : ∀ x,Ready (menu x) b (fun _ => L)) : Checkable n b r L (primary n L menu) := by
  apply Wind.checker (fun _ => Nat.le_max_left _ _)
  intro x k ok
  exact Nat.max_le.mpr ⟨Nat.mul_le_mul_left L ok.1,full hb (allow x) ok⟩

theorem complex (hb : 2≤b) (menu : Menu n) (sel : Column n) (guard : Picks n)
    (allow : ∀ x,Ready (menu x) b (fun _ => L))
    (per : ∀ x d,Ready (sel x d) b (fun a => if a.2=d then L else 0))
    (small : ∀ x d,(guard x d).length≤r) :
    Checkable n b r L (togetherH n L menu sel guard) := by
  apply Wind.checker (fun _ => Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  intro x k ok
  refine Nat.max_le.mpr ⟨(simple r (by omega) menu allow).2 _ _ ok,?_⟩
  obtain ⟨low,w,rfl,cover,inv,exam⟩ := ok
  have nil (_x : Normal n) (d : Bool) : AxisPrice ([] : List (Group (Number n))) d b L :=
    ⟨fun _ impossible => False.elim (by contradiction),fun _ => Nat.zero_le _⟩
  have h (d) : secondary n L x d sel guard≤L*axisCount d w :=
    Nat.max_le.mpr ⟨eachSide_le hb _ guard nil small cover inv exam d,
      side (by omega) d (per x d) low cover inv exam⟩
  rw [←both_axes w,Nat.mul_add]
  exact Nat.add_le_add (h true) (h false)

def Holds (n b r L : Nat) (S : Normal n) :=
  ∀ menu : Menu n,(∀ x,Ready (menu x) b (fun _ => L)) →
    primary n L menu S=L*score n S ∧
    Forced n (multiplicity (n/256)) L (score n S+2) S (primary n L menu) ∧
    (2≤b → ∀ (sel : Column n) (guard : Picks n),
      (∀ x d,Ready (sel x d) b (fun a => if a.2=d then L else 0)) →
      (∀ x d,(guard x d).length≤r) →
      togetherH n L menu sel guard S=L*score n S ∧
      Forced n (multiplicity (n/256)) L (score n S+2) S (togetherH n L menu sel guard))

theorem negative (big : 512≤n) :
    let q := n/256
    ∃ (S : Normal n) (p : Number n),
      (rowGoal n).1 p=Comb.corner n 0 0 ∧
      Family n (Comb.capacity n q) (multiplicity q) (depth q) S ∧
      Cut.Sharp n (Cut.wall n) p S ∧
      Cut.Stops n S (score n S+2) (Cut.sum n (Cut.wall n) p) ∧
      ∀ b r,1≤b → b<Comb.slots n q → r<Comb.capacity n q →
        jointAll n b r S=score n S ∧
        Forced n (multiplicity q) 1 (score n S+2) S (jointAll n b r) ∧
        ∀ L,0<L → Holds n b r L S := by
  obtain ⟨S,p,home,base,panels,high,main⟩ := Cut.divide big
  refine ⟨S,p,home,base,high,Cut.no_scan high,?_⟩
  intro b r hb small narrow
  obtain ⟨weak,force⟩ := main b r small narrow
  refine ⟨weak,force 1 (by decide) _ (joint_check n b r),?_⟩
  intro L pos menu allow
  have ok := panels.start small narrow
  have raw := simple r hb menu allow
  refine ⟨Wind.same ok raw (Nat.le_max_left _ _),force L pos _ raw,?_⟩
  intro hb sel guard per size
  have more := complex hb menu sel guard allow per size
  exact ⟨Wind.same ok more (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)),force L pos _ more⟩

#print axioms simple
#print axioms complex
#print axioms negative
end Geo.Drift
