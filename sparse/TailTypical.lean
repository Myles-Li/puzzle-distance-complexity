-- 由实键同时控制推出同一典型判据的指数尾界。只变更尾概率，不变更算法。
import sparse.TailRegion
namespace Ticket.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch ExactShift RatedLine
open SampleFlux (Cut Roster Test accept opt legal_md rawMD wins opt_le weighted readers)
variable {n N i j M k b R s J W L a d r t u x y h c D H l v G : Nat}
    {A : Board} {B : Nat → Board} {p : Cell}
variable (g : Guide n k b R s J W) (f : Pieces k h)

def safeZone (d D : Nat) (A : Board) :=
  ∀ i, i<h+1 →
    g.onlyReal f A false i≤(d+1)*price f R J D i ∧ g.onlyReal f A true i≤(d+1)*price f R J D i

theorem inZone (roster : Roster (Regular n) M B) (dw : W≤D*D)
    (bound : ∀ i, i≤h → f.extent (bursts R J) i≤G) :
    Reliable d M B (g.safeZone f d D) ((h+1)*(G+G)) := by
  have side (i : Nat) (ih : i<h+1) (post : Bool) :=
    g.fee_safe (d:=d) f roster dw post (Nat.le_of_lt_succ ih) (bound _ (Nat.le_of_lt_succ ih))
  exact Reliable.range (h+1) _ (fun i ih => (side i ih false).pair (side i ih true))

theorem paid (zone : g.safeZone f d D A) : g.actual f A ≤ (d+1)*realAverage f n b R J D := by
  have endpoint (post : Bool) :
      byLayer f n b (g.onlyReal f A post) ≤ (d+1)*byLayer f n b (price f R J D) := by
    rw [byLayer,byLayer,←total_mul]
    apply total_mono
    intro i ih
    rw [Nat.mul_left_comm (d+1)]
    apply Nat.mul_le_mul_left
    cases post
    · exact (zone i ih).1
    exact (zone i ih).2
  have e := Nat.mul_le_mul_right (weight f n b) (Nat.mul_le_mul_left 2 (zone 0 (by omega)).1)
  rw [Nat.mul_left_comm 2 (d+1),Nat.mul_assoc (d+1)] at e
  rw [actual,realAverage,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (endpoint _) (endpoint _)) e

theorem robust (roster : Roster (Regular n) M B) (ok : Margins n k R J W c t d) (dw : W≤D*D)
    (bound : ∀ i, i≤h → f.extent (bursts R J) i≤G)
    (limit : (d+1)*realAverage f n b R J D≤x) :
    Reliable d M B (g.regularSet f c x) (checks k R J + (h+1)*(G+G)) := by
  refine ((g.secure roster ok).pair (g.inZone (d:=d) f roster dw bound)).mono ?_
  exact fun _ e => ⟨e.1,Nat.le_trans (g.paid f e.2) limit⟩

#print axioms robust
end Ticket.Guide
