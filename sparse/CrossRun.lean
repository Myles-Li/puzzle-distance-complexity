-- 只给原始端点数据、名义线路供给、槽和边界附加费，从任意可解盘导出真滑步上界。
import sparse.CrossBooked
namespace Rated.Mixed.Trip.Packing
open SlideCore SharedGrid Freight
open SharedLine (total)
variable {k b R s n N P J h H sup cap : Nat}
    {w : Trip k R N P} {q : Mesh k b R s} (p : Packing w n b s q)
    {F : Nat → Cell} {A : Board} {z : Cell}

theorem run (pos : 0<N) (spare : N+3≤n*n)
    (ph : FirstPost w b s h H J sup cap) (pv : SecondPost w b s h H J sup cap)
    (src : ExactShift.Good n N F) (clear : ¬Covers N F z) (sol : SlideCore.Solvable n A z) :
    Run n A id z (corner n) (md n A z + 9000000*(markCost N A F (w.U b s) (w.T b s) +
      booked k b s n N P h H cap (total N p.lossH) (total N p.lossV)
        (total N p.oldH) (total N p.oldV))) := by
  obtain ⟨_,move⟩ := sol
  have active := move
  rw [←p.began] at active
  have r := (p.ready pos spare ph pv).appointment src clear active
  rw [p.began] at r
  exact r.weaken (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (p.billed ph pv pos spare) _)) _)

#print axioms run
end Rated.Mixed.Trip.Packing

