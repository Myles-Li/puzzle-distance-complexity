-- SPDX-License-Identifier: MIT
-- 若正反两个方向的预算都耗尽，转换只用原有模式，并在所有可解盘面上严格保持和。
import PayerSignedResult
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Drift
open Wind Axis
set_option maxHeartbeats 1200000
variable {n b k : Nat} {x : Normal n}
  {gs : List (Offer n)} {B : Full (Number n) → Nat}

def Tight (gs : List (Offer n)) (B : Full (Number n) → Nat) :=
  ∀ z,tot (fun g => toll g z) gs=(B z.1 : Int)

theorem preserve_tight (big : 2≤n) (ok : Usable gs b B) (tight : Tight gs B) :
    Tight (gs.map normalize) B := by
  intro z
  rw [mapped,←tight z]
  apply replace
  intro j h
  obtain ⟨x,v,best⟩ := (ok.1 j h).2.2
  exact if_pos (supported big best z.1)

theorem zero_gain (tight : Tight gs B) (z : Real n) : gain gs z=0 := by
  obtain ⟨a,s⟩ := z
  rw [gain_eq,tight,tight]
  exact Int.sub_self _

theorem equal_prices (ok : Ready gs b B) (tight : Tight gs B) (a : Full (Number n)) :
    total ((gs.map mirror).map (fun j => OptimalSearch.charge j a))=2*B a := by
  rw [List.map_map]
  change spent gs a=2*B a
  have h := pair_cost ok a
  rw [tight,tight] at h
  change (spent gs a:Int)=(B a:Int)+(B a:Int) at h
  omega

theorem equal_values (ok : Ready gs b B) (tight : Tight gs B)
    (solve : Walk (RealEdge n) x k (rowGoal n)) :
    2*tot (signed x) gs=(total ((gs.map mirror).map (bill x)):Int) := by
  obtain ⟨_,_,_,_,_,exam⟩ := paid_walk solve b 0
  obtain ⟨t,run,_⟩ := exam true [] (Nat.zero_le _)
  obtain ⟨u,_,active⟩ := paid_signs run
  rw [mirrored ok active (fun g _ => along solve g.pattern),
    flat _ _ (fun z _ => zero_gain tight z),Int.add_zero,List.map_map]
  rfl

theorem exact_conversion (big : 2≤n) (ok : Usable gs b B) (tight : Tight gs B) :
    ∃ js : List (Group (Number n)),
      js.map Group.labels=gs.map Offer.pattern ∧
      (∀ a,total (js.map (fun j => OptimalSearch.charge j a))=2*B a) ∧
      ∀ x k,Walk (RealEdge n) x k (rowGoal n) →
        2*tot (signed x) gs=(total (js.map (bill x)):Int) := by
  have valid := normalize_ready big ok
  have steady := preserve_tight big ok tight
  refine ⟨(gs.map normalize).map mirror,?_,equal_prices valid steady,?_⟩
  · rw [List.map_map,List.map_map]
    rfl
  intro x k solve
  rw [←identical ok x]
  exact equal_values valid steady solve

#print axioms zero_gain
#print axioms equal_values
#print axioms exact_conversion
end Geo.Drift
