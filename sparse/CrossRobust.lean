-- 同一判据同时管两端的供给、叶容量和距离。概率界只按检验个数相加。
import sparse.CrossDrift
namespace Ticket.Fold.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch
variable {n N i j M k b R s J Q L a d r t u x y h c D : Nat} {p q : Cell}
    {U V : Cell → Prop} {A : Board}
variable (g : Guide n k b R s Q J D)
variable (f : Pieces (k*D) h)
variable {H v K l P w : Nat} {B : Nat → Board}
open ExactShift

open SampleFlux (Roster)
def safeZone (x : Nat) (A : Board) :=
  ∀ i, i<h+1 →
    g.onlyReal f A false i≤price f R J x i ∧ g.onlyReal f A true i≤price f R J x i

theorem inZone (roster : Roster (Regular n) M B) (ok : Margins n k R Q J c d)
    (dw : Q/J+1≤v*w) (bound : ∀ i, i≤h → f.extent (blocks R J) i≤P) :
    Reliable d M B (g.safeZone f (v+w*d)) ((h+1)*(P+P)) := by
  have side (i : Nat) (ih : i<h+1) (post : Bool) :=
    g.fee_safe f roster ok dw post (Nat.le_of_lt_succ ih) (bound _ (Nat.le_of_lt_succ ih))
  exact Reliable.range (h+1) _ (fun i ih => (side i ih false).pair (side i ih true))

theorem paid (zone : g.safeZone f v A) : g.actual f A ≤ realAverage f n s R J v := by
  have endpoint (post : Bool) :
      byLayer f n s (g.onlyReal f A post) ≤ byLayer f n s (price f R J v) := by
    apply total_mono
    intro i ih
    apply Nat.mul_le_mul_left
    cases post
    · exact (zone i ih).1
    exact (zone i ih).2
  have e := Nat.mul_le_mul_right (weight f n s) (Nat.mul_le_mul_left 2 (zone 0 (by omega)).1)
  exact Nat.add_le_add (Nat.add_le_add (endpoint _) (endpoint _)) e

theorem robust (roster : Roster (Regular n) M B) (ok : Margins n k R Q J c d)
    (dw : Q/J+1≤v*w) (bound : ∀ i, i≤h → f.extent (blocks R J) i≤P)
    (limit : realAverage f n s R J (v+w*d)≤x) :
    Reliable d M B (g.regularSet f c x) (checks k D R J + (h+1)*(P+P)) := by
  refine ((g.secure roster ok).pair (g.inZone f roster ok dw bound)).mono ?_
  exact fun _ e => ⟨e.1,Nat.le_trans (g.paid f e.2) limit⟩

#print axioms robust
end Ticket.Fold.Guide

