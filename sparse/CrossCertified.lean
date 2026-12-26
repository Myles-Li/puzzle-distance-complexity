-- 任意盘的静态证书独立于可解性。使用证书时才给出可解性并还原为真正的空格滑步。
import sparse.CrossTransport
namespace Rated.Mixed
open SlideCore SharedGrid SharedLine.Spot TimedDrain RatedLine Freight
open SharedLine (total total_mono total_const total_change total_reverse total_add total_mul transpose)
variable {k b R s d i j t r u v x y l a c n N P Q J h H sup cap : Nat}
    {q : Mesh k b R s} {w : Trip k R N P} {F : Dest} {f : Nat → Cell} {A : Board}

open SlideCore.Finishing Trip Trip.Packing
variable {Y Z tick : Dest} {z : Cell}

inductive Certified (n : Nat) (A : Board) (B : Nat) : Prop where
  | via {N H V : Nat} {safe : Cell → Prop} {Xh Xv dh dv ext rounding : Dest}
      {G : Nat → Stage} {U T F : Nat → Cell}
      (t : Routes n N H V safe Xh dh Xv dv G ext rounding U T)
      (cornered : (G 0).blank 0=corner n)
      (src : ExactShift.Good n N F)
      (clear : ∀ j, j<N → A (F j)≠corner n)
      (cost : markCost N A F U T + t.overhead ≤ B) : Certified n A B

theorem Certified.solve (q : Certified n A d) (sol : SlideCore.Solvable n A z) :
    Run n A id z (corner n) (md n A z+9000000*d) := by
  cases q with
  | via t u src clear cost =>
    obtain ⟨_,w⟩ := sol
    have h := w
    rw [←u] at h
    have move := t.appointment src (p:=z) (A:=A) (by
      rintro ⟨j,hj,e⟩
      exact clear _ hj (e.symm ▸ (reached w).2.2)) h
    rw [u] at move
    exact move.weaken (Nat.add_le_add_left (Nat.mul_le_mul_left _ cost) _)

theorem furnish (q : Mesh k b R s) (pool : Pool (b-4) R s Q) (fit : k*b<n)
    (w : Trip k R (seats k R Q) P) (u : Assignment (seats k R Q) F)
    (src : ∀ j, j<seats k R Q → w.U b s j=flatRef k b R s (F j))
    (pos : 0<seats k R Q) (spare : seats k R Q+3≤n*n)
    (p : Orders w tick J sup cap) (bounds : Cross.Sizes k (thinSize k b) b h H J sup)
    (ok : ExactShift.Good n (seats k R Q) f)
    (clear : ∀ j, j<seats k R Q → A (f j)≠corner n)
    (cost : markCost (seats k R Q) A f (w.U b s) (w.T b s)≤x)
    (jumps : total (seats k R Q) (lagCost w b s n)≤y) :
    Certified n A (x+frameFee k b R s n (seats k R Q) P Q h H cap y) := by
  let pack := Trip.bind q pool fit w u src
  let first := p.first q bounds
  let second := p.second q bounds
  refine .via (pack.ready pos spare first second) pack.began ok clear (Nat.add_le_add cost ?_)
  refine Nat.le_trans (pack.billed first second pos spare) ?_
  exact booked_up _ _ _ _ _ _ _ _ _ (Trip.totalH u b s)
    (Nat.le_trans (Trip.totalV u w b s n) (Nat.add_le_add_right jumps _))
    (Nat.le_of_eq (SharedLine.zero_total _)) jumps

#print axioms Certified.solve
#print axioms furnish
end Rated.Mixed

