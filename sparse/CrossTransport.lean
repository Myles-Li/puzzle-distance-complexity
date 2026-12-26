-- 给出货物的大箱、自由坐标和时序后，到真实滑步的结论只依赖跨箱件数与定位、重启两笔总费。
import sparse.CrossAssign
namespace Rated.Mixed
open SlideCore SharedGrid SharedLine.Spot TimedDrain RatedLine Freight
open SharedLine (total total_mono total_const total_change total_reverse total_add total_mul transpose)
variable {k b R s d i j t r u v x y l a c n N P Q J h H sup cap : Nat}
    {q : Mesh k b R s} {w : Trip k R N P} {F : Dest} {f : Nat → Cell} {A : Board}

open Trip Trip.Packing
variable {Y Z tick : Dest} {z : Cell}

theorem charge_up (k b s N P h H cap : Nat) (e : x≤y) (j : u≤v) :
    allowanceH k b s N P h H cap x u ≤ allowanceH k b s N P h H cap y v :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ j) _)))

theorem booked_up (k b s n N P h H cap : Nat)
    (e : x≤y) (g : u≤v) (j : i≤l) (r : a≤c) :
    booked k b s n N P h H cap x u i a ≤ booked k b s n N P h H cap y v l c := by
  have hz := charge_up k b s N P h H cap e j
  have vz := charge_up k b s N P h H cap g r
  unfold booked terminalH terminalV lost
  omega

def frameFee (k b R s n N P Q h H cap jump : Nat) :=
  booked k b s n N P h H cap (Trip.allSpill k b R s Q) (jump+Trip.allSpill k b R s Q) 0 jump

theorem transport (q : Mesh k b R s) (pool : Pool (b-4) R s Q) (fit : k*b<n)
    (w : Trip k R (seats k R Q) P) (u : Assignment (seats k R Q) F)
    (src : ∀ j, j<seats k R Q → w.U b s j=flatRef k b R s (F j))
    (pos : 0<seats k R Q) (spare : seats k R Q+3≤n*n)
    (p : Orders w tick J sup cap) (bounds : Cross.Sizes k (thinSize k b) b h H J sup)
    (ok : ExactShift.Good n (seats k R Q) f)
    (clear : ¬Covers (seats k R Q) f z)
    (cost : markCost (seats k R Q) A f (w.U b s) (w.T b s)≤x)
    (jumps : total (seats k R Q) (lagCost w b s n)≤y)
    (sol : SlideCore.Solvable n A z) :
    Run n A id z (corner n) (md n A z+
      9000000*(x+frameFee k b R s n (seats k R Q) P Q h H cap y)) := by
  let pack := Trip.bind q pool fit w u src
  have walk := pack.run pos spare (p.first q bounds) (p.second q bounds) ok clear sol
  refine walk.weaken (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add cost ?_)) _)
  exact booked_up _ _ _ _ _ _ _ _ _ (Trip.totalH u b s)
    (Nat.le_trans (Trip.totalV u w b s n) (Nat.add_le_add_right jumps _))
    (Nat.le_of_eq (SharedLine.zero_total _)) jumps

#print axioms transport
end Rated.Mixed

