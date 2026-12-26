-- 换线、端点、登记和跨期清理的真实费用。库存贡献三次对数，登记窗口再贡献两次。
import sparse.CrossSystem
import sparse.CrossCalc
import sparse.CrossBooked
import sparse.CrossBounds
import sparse.CrossSegments
namespace Ticket.Fold.Unit.Big
open SlideCore SharedGrid Freight Rated
variable {n u x y z a c d w i j : Nat}
open Ticket.Scale (Est)

open Rated.Mixed.Trip Rated.Mixed.Trip.Packing

theorem subfleet (e : Big n u) :
    Amount u n (thinSize (bins u) (bulk n u)) 28 0 8 :=
  ((e.number 4).mul e.bin).mul (e.bin.mul e.thinB)
theorem localPrice (e : Big n u) :
    Amount u n (nearPrice (pitch n u)) 8 0 28 :=
  ((e.number 2).mul e.step).add (e.number 24)
theorem farPrice (e : Big n u) :
    Amount u n (oldPrice (bulk n u)) 12 0 6 :=
  e.wideB.add (e.number 4)
theorem maximum (e : Big n u) :
    Amount u n (maxRate (nearPrice (pitch n u)) (oldPrice (bulk n u))) 12 0 146 :=
  ((e.number 4).mul ((e.localPrice.add e.farPrice).add (e.number 2))).add (e.number 2)
theorem ranks (e : Big n u) :
    Amount u n (priceCap (bins u) (res u) (blocks (res u) (stages u))) 32 0 16 :=
  (e.G.mul ((e.number 2).mul (e.bin.mul ((e.number 4).mul e.bin)))).mul ((e.number 2).mul e.J)
theorem resets (e : Big n u) :
    Amount u n (restart n (bins u) (res u) (pitch n u) (stages u)) 40 0 196 :=
  ((e.number 2).mul e.side).add (((e.number 6).mul e.step).mul e.ranks)
theorem loops (e : Big n u) : Amount u n (RatedLine.Cross.layers (height n)) 0 1 5 :=
  ((e.number 4).mul (e.level.small (Nat.le_succ _))).add (e.number 1)
theorem table (e : Big n u) : Amount u n (RatedLine.Cross.windows (height n)) 0 2 21 := by
  have w := e.level.small (Nat.le_succ _)
  exact (w.add (e.number 2)).mul (((e.number 2).mul w).add (e.number 5))
theorem speed (e : Big n u) :
    Amount u n (RatedLine.Cross.serviceFee (height n) (high u)) 8 2 8000000 :=
  (e.number 8).mul (e.level.mul (e.loops.mul ((e.number 2).mul e.H)))
theorem stock (e : Big n u) :
    Amount u n (capStock (bins u) (bulk n u) (height n) (high u) (limit u)) 28 3 64000008 :=
  ((e.number 4).mul e.bin).mul ((e.bin.mul e.wideB).add (e.level.mul (e.speed.mul e.W)))

theorem swapCount (e : Big n u) :
    Amount u n (unitSwap (bins u) (bulk n u) n (N n u)) 40 0 2000000000 := by
  have a := ((e.cards.add (e.number 1)).mul (e.number 8)).add
    ((e.subfleet.add e.subfleet).mul e.farPrice)
  have w := (e.number 4000000).mul (((e.number 2).mul a).add (e.side.mul e.side))
  exact w.mono (by decide) (by decide) (by decide)

theorem allowance (e : Big n u) (a : Amount u n x 44 0 440) (z : Amount u n y 40 0 196) :
    Amount u n (allowanceH (bins u) (bulk n u) (pitch n u) (N n u) (phases (res u))
      (height n) (high u) (limit u) x y) 48 5 250000000000 := by
  have h := e.cards.mul (((e.number 4).mul (e.localPrice.add (e.number 2))).add (e.number 2))
  have q := ((e.number 1).add e.table).mul (h.add ((e.number 4).mul a))
  have m := e.maximum.add ((e.number 16).mul e.wideB)
  have v := e.P.mul (e.table.mul ((m.mul e.stock).add ((e.number 4).mul z)))
  exact (q.add v).mono (by decide) (by decide) (by decide)

theorem lostCount (e : Big n u) (a : Amount u n x 44 0 440) :
    Amount u n (terminalH (bins u) (bulk n u) (pitch n u) (N n u) (phases (res u))
      (height n) (high u) (limit u) x) 48 3 1000000000 := by
  have q := (e.cards.mul ((e.number 3).mul e.localPrice)).add a
  have r := q.add ((e.number 4).mul (e.subfleet.mul (e.bin.mul e.thinB)))
  have z := e.farPrice.mul (e.P.mul ((e.number 2).mul (e.subfleet.add e.stock)))
  exact (r.add z).mono (by decide) (by decide) (by decide)

def moveFee (n u : Nat) :=
  routing n (bins u) (bulk n u) (res u) (pitch n u) (packets n u) (stages u)
    (height n) (high u) (limit u)

theorem move_cost (e : Big n u) :
    Amount u n (moveFee n u) 48 5 2000000000000000 := by
  have x := e.hidden.mono (Nat.le_refl _) (Nat.le_refl _) (show 244≤440 by decide)
  have y := e.resets.add e.hidden
  have dock := (e.number 10).mul (e.cards.mul ((e.number 4).mul e.bin))
  have p := (e.allowance y e.resets).add dock
  have q := ((p.add (e.allowance x (e.resets.small (Nat.zero_le _)))).add dock).add
    (e.cards.mul (e.number 98))
  have a := e.cards.add (((e.number 2992).mul q).add (e.P.mul e.swapCount))
  have l := a.add (e.lostCount x)
  have r := l.add (e.lostCount y)
  have z := ((r.add (e.side.mul e.slots)).add (e.side.mul e.side)).add e.side
  exact z.mono (by decide) (by decide) (by decide)

#print axioms move_cost
end Ticket.Fold.Unit.Big

