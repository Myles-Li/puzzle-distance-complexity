-- SPDX-License-Identifier: MIT
import MDBBonus
/-! 把无额外代价的双射推广到带一条多两步解的普通滑块拼图实例。 -/
namespace MDBudget.Match
open MDCalls MDGrid MDVisit MDJoin Parking Belt.Reversed OptimalSearch
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 2600
variable {A T C : Type} [DecidableEq T] [DecidableEq C]
    {N : MDFlow.Net T C} {P : A → Prop} {f : A → T → Bool}
    {g : (T → Bool) → A} {xs : A → List (MDFlow.Port T C)}
    {ρ : T → Bool} {ys : List (MDFlow.Port T C)}

def paid (N : MDFlow.Net T C) (ρ : T → Bool) (ys : List (MDFlow.Port T C)) :=
  Arrow.toList (side N) (Script.send N ρ ys)

theorem paid_ok (v : MDFlow.Valid N ρ ys) (g₁ : ρ N.guard=true) :
    Arrow.Moves (side N) (start N) (paid N ρ ys) (rowGoal (side N)) ∧
    (paid N ρ ys).length=M N+2 := by
  obtain ⟨p,l,_⟩ := Script.send_ok _ v
  refine ⟨(Arrow.encode p).1,?_⟩
  rw [paid,Arrow.to_length,l,score,g₁]
  rfl

namespace Law
variable (r : Law N P f g xs)

theorem low :
    ground N ↔ ∃ a,P a := by
  constructor
  · intro h
    obtain ⟨w,e,v⟩ := word_of_walk h.1
    exact r.exists_iff.mp ⟨_,(Arrow.encode v).1,(Arrow.to_length _ _).trans e⟩
  exact fun ⟨_,h⟩ => r.minimum h

theorem high (v : MDFlow.Valid N ρ ys) (g₁ : ρ N.guard=true) :
    shortest N (paid N ρ ys) ↔ ¬∃ a,P a := by
  obtain ⟨p,e⟩ := paid_ok v g₁
  constructor
  · intro h k
    have u := h.2.2 _ (r.low.mpr k).1
    omega
  intro no
  refine ⟨p,?_,?_⟩
  · have z := (Arrow.decode p).walk
    rwa [Arrow.of_length] at z
  intro k o
  have t : ¬k=M N := by
    intro eq
    subst k
    exact no (r.low.mp ⟨o,fun _ step => Geo.score_le step⟩)
  have j : ∃ i,k=M N+2*i := by
    rw [score]
    exact (printed N).parity o
  obtain ⟨_,_⟩ := j
  omega

theorem exact (v : MDFlow.Valid N ρ ys) (g₁ : ρ N.guard=true) :
    Exact (RealEdge (side N)) (start N) (rowGoal (side N)) (M N+2) ↔ ¬∃ a,P a := by
  rw [←r.high v g₁,shortest,(paid_ok v g₁).2]
  exact ⟨fun h => ⟨(paid_ok v g₁).1,h⟩,And.right⟩

#print axioms low
#print axioms high
#print axioms exact
end Law
end MDBudget.Match
