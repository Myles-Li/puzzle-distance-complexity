-- SPDX-License-Identifier: MIT
-- 有限的任意方向价都可转为非负轴价。用不到的价签不影响目标距离，正反合价为负时清零。
import PayerSignedLoop
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Drift
open Wind Axis
set_option maxHeartbeats 1200000
variable {n k b : Nat} {x y : Normal n} {g : Offer n} {v : Int}
  {gs : List (Offer n)} {B : Full (Number n) → Nat}

def normalize (g : Offer n) : Offer n :=
  ⟨g.pattern,fun z => if 0≤g.price (z.1,true)+g.price (z.1,false) then g.price z else 0⟩

theorem stable_normalize (g : Offer n) : Stable (normalize g) := by
  intro q
  by_cases h : 0≤g.price (q,true)+g.price (q,false) <;> simp [normalize,h]

theorem keeps (best : Least x g v) {s t : View n g.pattern} {l : List (Face n)}
    (p : Travel g.pattern s l t) (go : ∃ u,Travel g.pattern (finish g.pattern) u s) :
    tot (normalize g).price l=tot g.price l := by
  induction p with
  | root => rfl
  | @snoc _ _ _ z path e ih =>
    have h : Nonnegative g z.1 := bounded best (by
      obtain ⟨u,first⟩ := go
      exact ⟨_,first.join path⟩) e
    have eq : (normalize g).price z=g.price z := if_pos h
    rw [add_tot,add_tot,ih]
    simp [tot,eq]

theorem regular (best : Least x g v) {w : Int} :
    Least y (normalize g) w ↔ Least y g w := by
  have each (l) (p : Road y g.pattern l) : tot (normalize g).price l=tot g.price l :=
    keeps best p (retreat p)
  constructor
  · rintro ⟨⟨l,p,rfl⟩,low⟩
    rw [each l p]
    refine ⟨⟨l,p,rfl⟩,?_⟩
    intro m q
    rw [←each l p,←each m q]
    exact low m q
  rintro ⟨⟨l,p,rfl⟩,low⟩
  refine ⟨⟨l,p,each l p⟩,?_⟩
  intro m q
  rw [each m q]
  exact low m q

def Usable (gs : List (Offer n)) (b : Nat) (B : Full (Number n) → Nat) :=
  (∀ g,g∈gs → g.pattern.length≤b ∧ Distinct g.pattern ∧ ∃ x v,Least x g v) ∧
  ∀ z,tot (fun g => toll g z) gs≤(B z.1 : Int)

theorem normalize_ready (big : 2≤n) (ok : Usable gs b B) : Ready (gs.map normalize) b B := by
  constructor
  · intro g mem
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨(ok.1 j h).1,(ok.1 j h).2.1,stable_normalize _⟩
  intro z
  rw [mapped]
  have eq : tot (fun j => toll (normalize j) z) gs=tot (fun j => toll j z) gs := by
    apply replace
    intro j h
    obtain ⟨x,v,best⟩ := (ok.1 j h).2.2
    exact if_pos (supported big best z.1)
  rw [eq]
  exact ok.2 z

theorem finite_symmetrize (big : 2≤n) (ok : Usable gs b B) (hb : 1≤b) :
    ∃ js : List (Group (Number n)),
      (∀ j,j∈js → j.labels.length≤b ∧ Distinct j.labels) ∧
      (∀ a,total (js.map (fun j => OptimalSearch.charge j a))=2*B a) ∧
      ∀ x k,Walk (RealEdge n) x k (rowGoal n) →
        (∀ g,g∈gs → Least x g (signed x g)) ∧
        2*tot (signed x) gs≤(total (js.map (bill x)):Int) := by
  obtain ⟨js,clean,legal,dom⟩ := symmetrize (normalize_ready big ok) hb
  refine ⟨js,clean,legal,?_⟩
  intro y k p
  obtain ⟨best,le⟩ := dom y k p
  have witness (g) (h : g∈gs) : Least y g (signed y (normalize g)) := by
    obtain ⟨x,v,q⟩ := (ok.1 g h).2.2
    exact (regular q).mp (best _ (List.mem_map.mpr ⟨g,h,rfl⟩))
  refine ⟨?_,?_⟩
  · intro g h
    rw [signed_spec (witness g h)]
    exact witness g h
  rw [mapped] at le
  rw [replace (signed y) (fun g => signed y (normalize g)) gs
    (fun g h => signed_spec (witness g h))]
  exact le

#print axioms stable_normalize
#print axioms regular
#print axioms normalize_ready
#print axioms finite_symmetrize
end Geo.Drift
