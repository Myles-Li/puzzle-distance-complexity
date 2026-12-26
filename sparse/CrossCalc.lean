-- 费用单项估计。次数 d,r 依次代表 u 和二进制长度，完整展开均按正数作上界代换。
import sparse.CrossGuard
import sparse.ScaleCalc
namespace Ticket.Fold.Unit.Big
open SlideCore SharedGrid Freight Rated
variable {n u x y z a c d w i j : Nat}
open Ticket.Scale (Est)

abbrev Amount (u n x d r c : Nat) := Est u (height n) x d r c

theorem number (e : Big n u) (v : Nat) : Amount u n v 0 0 v := Est.num _ v e.pos
theorem side (e : Big n u) : Amount u n n 20 0 2 := Est.easy _ e.pos e.upper
theorem bin (e : Big n u) : Amount u n (bins u) 8 0 1 := Est.exactPow _ _ e.pos
theorem wideB (e : Big n u) : Amount u n (bulk n u) 12 0 2 := Est.easy _ e.pos e.bulk_hi
theorem thinB (e : Big n u) : Amount u n (bulk n u-4) 12 0 2 := e.wideB.small (Nat.sub_le _ _)
theorem step (e : Big n u) : Amount u n (pitch n u) 8 0 2 := Est.easy _ e.pos e.pitch_hi
theorem W (e : Big n u) : Amount u n (limit u) 12 0 2 := (e.number 2).mul (Est.exactPow _ _ e.pos)
theorem J (e : Big n u) : Amount u n (res u) 4 0 1 := Est.exactPow _ _ e.pos
theorem H (e : Big n u) : Amount u n (high u) 8 0 100000 := (e.number 100000).mul e.bin
theorem level (e : Big n u) : Amount u n (height n+1) 0 1 1 := Est.ylog _ e.pos
theorem P (e : Big n u) : Amount u n (phases (res u)) 8 0 1 := e.J.mul e.J
theorem G (e : Big n u) : Amount u n (blocks (res u) (stages u)) 12 0 1 := e.P.mul e.J
theorem cards (e : Big n u) : Amount u n (N n u) 40 0 4 :=
  (e.side.mul e.side).small (by have := e.dummy;omega)
theorem slots (e : Big n u) : Amount u n (n*n-N n u) 28 0 23 := Est.easy _ e.pos e.slack
theorem hidden (e : Big n u) : Amount u n
    (Rated.Mixed.Trip.allSpill (bins u) (bulk n u) (res u) (pitch n u) (Q n u)) 44 0 244 :=
  Est.easy _ e.pos e.damage
theorem tail (e : Big n u) : Amount u n (drift u+walk u*fail u) 5 0 3 :=
  ((e.number 2).mul (Est.exactPow _ 5 e.pos)).add
    ((Est.exactPow _ 3 e.pos).mul (Est.exactPow _ 2 e.pos))
theorem charge (e : Big n u) : Amount u n (2*pitch n u*foldSide u) 10 0 4 :=
  ((e.number 2).mul e.step).mul (Est.exactPow _ 2 e.pos)

#print axioms hidden
end Ticket.Fold.Unit.Big

