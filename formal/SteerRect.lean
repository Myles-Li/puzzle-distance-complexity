-- SPDX-License-Identifier: MIT
-- 单个矩形计数的动态规划。剩余格数、剩余好牌数、已命中数三个整数就足够。
import SteerHits
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n r : Nat}

theorem group (r : Nat) (g : Nat → Bool) (a b : Nat) :
    total r (fun i => if g i then a else b) =
      tally r g*a+(r-tally r g)*b := by
  have bd := deficit (m:=r) (R:=1) (fun i => bit (g i))
    (by intro i _;simp only [bit];split <;> omega)
  simp only [Nat.mul_one] at bd
  have h : r-tally r g=total r (fun i => 1-bit (g i)) := by unfold tally;omega
  rw [h,tally,Nat.mul_comm _ a,Nat.mul_comm _ b,←total_mul,←total_mul,←total_add]
  apply total_change
  intro i _
  cases g i <;> simp [bit]

def reject (w : Ticket.Watch) (x : Nat) :=
  if w.lower then if w.bound≤x then 0 else 1 else if x≤w.bound then 0 else 1

theorem reject_eq (w : Ticket.Watch) (x : Nat) :
    reject w x=Ticket.indicator (¬w.ok x) := by
  simp only [reject,Ticket.indicator,Ticket.Watch.ok]
  split <;> split <;> rfl

def countDP (n : Nat) (w : Ticket.Watch) : Nat → Nat → Nat → Nat
  | 0,_,c => reject w c
  | r+1,b,c => b*countDP n w r (b-1) (c+source n w.region r)+(r+1-b)*countDP n w r b c

def watch (n : Nat) (w : Ticket.Watch) (r : Nat) (A : Board) :=
  countDP n w r (left n w.region A r) (fixed n w.region A r)

theorem watch_eq (w : Ticket.Watch) (h : r≤n*n) (A : Board) :
    watch n w r A=mix n (fun X => Ticket.indicator (¬w.pass n X)) r A := by
  induction r generalizing A with
  | zero =>
    simp only [watch,countDP,at_end,mix,Ticket.Watch.pass,reject_eq]
  | succ r ih =>
    let s := w.region
    let b := left n s A (r+1)
    let c := fixed n s A (r+1)
    let D := countDP n w r
    have step := group (r+1) (color n s A) (D (b-1) (c+source n s r)) (D b c)
    refine Eq.trans step.symm ?_
    rw [mix];apply total_change
    intro i hi
    rw [←ih (by omega),watch,lose _ _ h hi,gain _ _ h hi]
    dsimp only [s,b,c,D,mark]
    cases color n w.region A i <;> simp [bit]

#print axioms group
#print axioms reject_eq
#print axioms watch_eq
end BoardSpread.Steer

