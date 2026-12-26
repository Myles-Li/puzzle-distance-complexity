-- SPDX-License-Identifier: MIT
-- 从任意可解盘出发，先用短滑步到达通过所有检验的近邻，再执行原有的折叠运输。
import SteerGuard
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

open Ticket.Fold.Unit SlideCore.Finishing
variable {n u l z : Nat} {X : Board} {p : Cell} {L : List Ticket.Watch}
    {e : Big n u} {g : Fixed n u}

noncomputable def changes (n z : Nat) (L : List Ticket.Watch) (X : Board) :=
  (output n z (fault n L) X).1

noncomputable def billOf (n u l z : Nat) (L : List Ticket.Watch) (X : Board) :=
  rawMD n X+min (allowance n u+spare n (2*changes n z L X)) (K*(n*n*l))

theorem route (a : Guard e g L) (hz : 0<z) (sol : SlideCore.Solvable n X p) :
    Run n X id p (corner n) (rawMD n X+(allowance n u+spare n (2*changes n z L X))) := by
  obtain ⟨k,w⟩ := sol
  have x := (moved w.reverse (regular_id n)).1
  let Y := (output n z (fault n L) X).2
  obtain ⟨reg,zero,H,rel,size⟩ := nearby x a.2.1.pos hz
  obtain ⟨⟨q,yes⟩,test⟩ := a.2.2 Y zero
  have go := e.all_runs g Y test q yes
  rw [←legal_md yes] at go
  have short := jump_span e.nbig (w.trans go.reverse) reg rel
  have md : rawMD n Y≤rawMD n X+2*n*H.length := md_gap reg rel
  have len : H.length≤2*(2*changes n z L X) := by unfold changes;omega
  have a1 := Nat.mul_le_mul_left (rate n) (Nat.add_le_add_right len 5)
  have a2 := Nat.mul_le_mul_left (2*n) len
  refine (short.trans go).weaken ?_
  unfold spare
  omega

theorem minroute (a : Guard e g L) (hz : 0<z) (rt : Root n l)
    (sol : SlideCore.Solvable n X p) :
    Run n X id p (corner n) (billOf n u l z L X) := by
  unfold billOf
  rw [Nat.min_def]
  split
  · exact route a hz sol
  rw [legal_md sol]
  exact square_bound e.nbig rt sol

#print axioms route
#print axioms minroute
end BoardSpread.Steer

