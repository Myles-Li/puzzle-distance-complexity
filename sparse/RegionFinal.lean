-- 对任意具体可解盘，直接用确定性的提议统计判据取得真实滑步。
import sparse.RegionHits
namespace Ticket.Offers
open SlideCore SharedGrid Freight MultiMatch Rated RatedLine
variable {k W h b s R J n c H a x : Nat} {pre post : Nat → Nat}
    {A : Board} {p : Cell}

theorem execute (z : Program n k b R s W J) (f : Pieces k h)
    (u : Offers k (bursts R J)) (prices : Sizes b a H J c k)
    (cover : u.Plenty (n*n) c)
    (left : Capacity (u.tree z.setup.full f (n*n) false))
    (right : Capacity (u.tree z.setup.full f (n*n) true))
    (ok : u.Valid n b s J (period z.setup.width) A pre post)
    (cost : u.bill z.setup.full f n b pre post≤x) (sol : SlideCore.Solvable n A p) :
    Run n A id p (corner n) (md n A p+9000000*(x+routing n k b R s W J a H)) := by
  rw [←SampleFlux.legal_md sol]
  exact (u.cert z f prices cover left right ok cost).solve sol

#print axioms execute
end Ticket.Offers
