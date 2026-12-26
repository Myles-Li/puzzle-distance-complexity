-- 原盘与微箱坐标的接口。只用两端的总定位误差和重启费用，显式给出实步预算。
import sparse.MeshAssign
namespace Rated.Trip
open SlideCore SharedGrid SharedLine.Spot TimedDrain RatedLine Packing
open SharedLine (total)
variable {k b R s d i j t r u v x y l a c n N P Q J h H sup cap : Nat}
    {q : Mesh k b R s} {w : Trip k R N P} {F : Dest} {f : Nat → Cell} {A : Board}

theorem charged_up (N P a c W stock : Nat) (le : x≤y) :
    charged N P a c W stock x≤charged N P a c W stock y := by
  have h := Nat.mul_le_mul_left 4 le
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _) h))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_refl _) h))

theorem booked_up (k b s n N P h H J cap : Nat) (le : x≤y) (lv : u≤v) :
    booked k b s n N P h H J cap x u≤booked k b s n N P h H J cap y v := by
  have a := charged_up N P (nearPrice s) (oldPrice b) (grades h) (capStock k h H J cap) le
  have c := charged_up N P (nearPrice s) (oldPrice b) (grades h) (capStock k h H J cap) lv
  unfold booked allowanceH terminalH terminalV lost
  omega

def frameFee (k b R s n N P Q h H J cap jump : Nat) :=
  booked k b s n N P h H J cap (allSpill k b R s Q) (jump+allSpill k b R s Q)

theorem cert (q : Mesh k b R s) (pool : Pool (b-4) R s Q) (fit : k*b<n)
    (w : Trip k R (seats k R Q) P) (u : Assignment (seats k R Q) F)
    (src : ∀ j, j<seats k R Q → w.U b s j=seatRef k b R s (F j))
    (pos : 0<seats k R Q) (spare : seats k R Q+3≤n*n)
    (ph : FirstPost w b s h H J sup cap) (pv : SecondPost w b s h H J sup cap)
    (ok : ExactShift.Good n (seats k R Q) f)
    (clear : ∀ j, j<seats k R Q → A (f j)≠corner n)
    (cost : markCost (seats k R Q) A f (w.U b s) (w.T b s)≤x)
    (jumps : total (seats k R Q) (lagCost w b s n)≤y) :
    SampleFlux.Certified n A (x+frameFee k b R s n (seats k R Q) P Q h H J cap y) := by
  let p := bind q pool fit w u src
  refine (p.ready pos spare ph pv).cert p.began ok clear
    (Nat.add_le_add cost (Nat.le_trans (p.billed ph pv pos spare) ?_))
  exact booked_up _ _ _ _ _ _ _ _ _ _ (totalH u b s)
    (Nat.le_trans (totalV u w b s n) (Nat.add_le_add_right jumps _))

theorem run (q : Mesh k b R s) (pool : Pool (b-4) R s Q) (fit : k*b<n)
    (w : Trip k R (seats k R Q) P) (u : Assignment (seats k R Q) F)
    (src : ∀ j, j<seats k R Q → w.U b s j=seatRef k b R s (F j))
    (pos : 0<seats k R Q) (spare : seats k R Q+3≤n*n)
    (ph : FirstPost w b s h H J sup cap) (pv : SecondPost w b s h H J sup cap)
    (ok : ExactShift.Good n (seats k R Q) f)
    (clear : ∀ j, j<seats k R Q → A (f j)≠corner n)
    (cost : markCost (seats k R Q) A f (w.U b s) (w.T b s)≤x)
    (jumps : total (seats k R Q) (lagCost w b s n)≤y)
    {z : Cell} (sol : SlideCore.Solvable n A z) :
    Run n A id z (corner n) (Freight.md n A z+9000000*(x+frameFee k b R s n (seats k R Q) P Q h H J cap y)) := by
  rw [←SampleFlux.legal_md sol]
  exact (cert q pool fit w u src pos spare ph pv ok clear cost jumps).solve sol

#print axioms cert
#print axioms run
end Rated.Trip
