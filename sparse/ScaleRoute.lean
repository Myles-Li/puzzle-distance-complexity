-- 对实步核算中的库存上限、换线费、过线费、清理费和终态恢复费逐项封顶。
import sparse.ScaleCalc
namespace Ticket.Scale.Big
open SlideCore SharedGrid Freight Rated RatedLine Rated.Trip Rated.Trip.Packing
variable {n u x : Nat}

theorem fleet (e : Big n u) :
    Amount u n (full (bins u) (bulk n u)) 25 0 8 :=
  ((e.number 4).mul e.bin).mul (e.bin.mul e.wideB)
theorem subfleet (e : Big n u) :
    Amount u n (thinSize (bins u) (bulk n u)) 25 0 8 :=
  ((e.number 4).mul e.bin).mul (e.bin.mul e.thinB)
theorem localPrice (e : Big n u) :
    Amount u n (nearPrice (pitch n u)) 8 0 28 :=
  ((e.number 2).mul e.step).add (e.number 24)
theorem farPrice (e : Big n u) :
    Amount u n (oldPrice (bulk n u)) 9 0 6 :=
  e.wideB.add (e.number 4)
theorem maximum (e : Big n u) :
    Amount u n (maxRate (nearPrice (pitch n u)) (oldPrice (bulk n u))) 9 0 146 :=
  ((e.number 4).mul ((e.localPrice.add e.farPrice).add (e.number 2))).add (e.number 2)
theorem ranks (e : Big n u) :
    Amount u n (cap (bins u) (bursts u (stages u))) 25 0 8 :=
  e.G.mul ((e.number 2).mul (e.bin.mul ((e.number 4).mul e.bin)))
theorem resets (e : Big n u) :
    Amount u n (restart n (bins u) u (bulk n u) (stages u)) 34 0 52 :=
  ((e.number 2).mul e.side).add (((e.number 3).mul e.wideB).mul e.ranks)
theorem loops (e : Big n u) : Amount u n (rounds (height n)) 0 1 4 :=
  ((e.number 2).mul (e.level.small (Nat.le_succ _))).add (e.number 2)
theorem table (e : Big n u) : Amount u n (grades (height n)) 0 2 5 :=
  e.level.mul ((e.level.small (Nat.le_succ _)).add (e.number 4))
theorem speed (e : Big n u) :
    Amount u n (stockTime (height n) (high u) (stages u)) 8 2 1600002 :=
  ((e.number 2).mul e.J).add (e.level.mul (e.loops.mul ((e.number 4).mul e.H)))
theorem stock (e : Big n u) :
    Amount u n (capStock (bins u) (height n) (high u) (stages u) (packets n u)) 25 2 12800016 :=
  ((e.number 4).mul e.bin).mul (e.W.mul e.speed)

theorem swapCount (e : Big n u) :
    Amount u n (unitSwap (bins u) (bulk n u) n (N n u)) 34 0 2000000000 := by
  have a := ((e.cards.add (e.number 1)).mul (e.number 8)).add
    ((e.fleet.add e.subfleet).mul e.farPrice)
  have u := (e.number 4000000).mul (((e.number 2).mul a).add (e.side.mul e.side))
  exact u.mono (by decide) (by decide) (by decide)

theorem allowance (e : Big n u) (a : Amount u n x 35 0 264) :
    Amount u n (allowanceH (bins u) (bulk n u) (pitch n u) (N n u) (phases u)
      (height n) (high u) (stages u) (packets n u) x) 42 2 2000000000 := by
  have h := e.cards.mul (((e.number 4).mul (e.localPrice.add (e.number 2))).add (e.number 2))
  have q := ((e.number 1).add e.table).mul (h.add ((e.number 4).mul a))
  have v := e.P.mul ((e.maximum.mul (e.P.mul e.stock)).add ((e.number 4).mul a))
  exact (q.add v).mono (by decide) (by decide) (by decide)

theorem lostCount {L D : Nat} (e : Big n u) (a : Amount u n x 35 0 264)
    (l : Amount u n L 25 0 8) (d : Amount u n D 17 0 2) :
    Amount u n (lost (N n u) (phases u) L D (nearPrice (pitch n u)) (oldPrice (bulk n u))
      (capStock (bins u) (height n) (high u) (stages u) (packets n u)) x) 42 2 200000000 := by
  have q := (e.cards.mul ((e.number 3).mul e.localPrice)).add a
  have r := q.add ((e.number 4).mul (l.mul d))
  have z := e.farPrice.mul (e.P.mul ((e.number 2).mul (l.add (e.P.mul e.stock))))
  exact (r.add z).mono (by decide) (by decide) (by decide)

def moveFee (n u : Nat) :=
  routing n (bins u) (bulk n u) u (pitch n u) (packets n u) (stages u) (height n) (high u)

theorem move_cost (e : Big n u) :
    Amount u n (moveFee n u) 42 2 20000000000000 := by
  have x := e.hidden.mono (Nat.le_refl _) (Nat.le_refl _) (show 212≤264 by decide)
  have y := e.resets.add e.hidden
  have p := (e.allowance y).add ((e.number 10).mul (e.cards.mul ((e.number 4).mul e.bin)))
  have q := (p.add (e.allowance x)).add (e.cards.mul (e.number 98))
  have a := e.cards.add (((e.number 2992).mul q).add (e.P.mul e.swapCount))
  have l := a.add (e.lostCount x e.fleet (e.bin.mul e.wideB))
  have r := l.add (e.lostCount y e.subfleet (e.bin.mul e.thinB))
  have z := ((r.add (e.side.mul e.slots)).add (e.side.mul e.side)).add e.side
  exact z.mono (by decide) (by decide) (by decide)

#print axioms move_cost
end Ticket.Scale.Big
