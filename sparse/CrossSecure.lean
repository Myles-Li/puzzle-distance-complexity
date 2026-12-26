-- 仅用每小段的容量下界控制两侧保护条件。无需各检验独立。
import sparse.CrossQuote
import sparse.AverageCover
import sparse.CrossTail
namespace Ticket.Fold.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch
variable {n N i j M k b R s J Q L a d r t u x y h c D : Nat} {p q : Cell}
    {U V : Cell → Prop} {A : Board}
variable (g : Guide n k b R s Q J D)
variable (f : Pieces (k*D) h)
variable {H v K l P w : Nat} {B : Nat → Board}
open ExactShift

open SampleFlux (Roster)

def checks (k D R J : Nat) :=
  blocks R J*(2*(k*(k*(k*2)))) + blocks R J*(2*((k*D*(k*D))*2))

structure Margins (n k R Q J c d : Nat) : Prop where
  positive : 0<d
  width : 9*d≤Q/J
  supply : 3*((n*n)*(c+d))≤supplyMean k R Q (Q/J)

def flow (t r a i j c : Nat) (A : Board) :=
  c≤(g.supplyH t r a i j).count n A ∧ c≤(g.supplyV t r a i j).count n A

def free (t r : Nat) (p : Cell) (A : Board) :=
  (g.guarded false t r p).count n A≤g.amount t ∧ (g.guarded true t r p).count n A≤g.amount t

theorem flow_safe (roster : Roster (Regular n) M B)
    (ok : Margins n k R Q J c d)
    (tg : t<blocks R J) (r2 : r<2) (ak : a<k) (ik : i<k) (jk : j<k) :
    Reliable d M B (g.flow t r a i j c) 2 := by
  have high : 3*((n*n)*(c+d))≤supplyMean k R Q (g.amount t) :=
    Nat.le_trans ok.supply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (divide_mono (by decide : 0<2) (width_bound g.z.setup.stages R Q t).1))))
  have pos := Nat.mul_pos (show 0<3 by decide)
    (Nat.mul_pos (show 0<n*n by have := g.z.numbers.spare;omega)
      (show 0<c+d by have := ok.positive;omega))
  have low (q : SampleFlux.Cut) (eq : q.center n=supplyMean k R Q (g.amount t)) :
      Reliable d M B (fun A => c≤q.count n A) 1 :=
    Reliable.few roster q (by rw [eq];exact Nat.lt_of_lt_of_le pos high)
      (by rw [eq];exact high)
  exact (low _ (g.hit_H tg r2 ak ik jk)).pair (low _ (g.hit_V tg r2 ak ik jk))

theorem amount_low (ok : Margins n k R Q J c d) (t : Nat) : 9*d≤g.amount t :=
  Nat.le_trans ok.width (width_bound g.z.setup.stages R Q t).1

theorem free_safe (roster : Roster (Regular n) M B)
    (ok : Margins n k R Q J c d)
    (tg : t<blocks R J) (r2 : r<2) {p : Cell} (pk : inside (k*D) p) :
    Reliable d M B (g.free t r p) 2 := by
  have low := g.amount_low ok t
  have v := ok.positive
  have full : quota k R Q≤n*n := by rw [lengths];exact g.z.fit
  have price : 4*(g.amount t/2*quota k R Q) ≤ 3*((n*n)*(g.amount t-3*d+1)) := by
    rw [←Nat.mul_assoc,Nat.mul_left_comm 3,Nat.mul_comm (n*n)]
    exact Nat.mul_le_mul (by omega) full
  have high (q : SampleFlux.Cut) (eq : q.center n=g.amount t/2*quota k R Q) :
      Reliable d M B (fun A => q.count n A≤g.amount t) 1 :=
    Reliable.many roster q (by rw [eq];exact Nat.mul_pos (by omega) g.z.setup.pos)
      (by rw [eq];exact price) (by omega)
  exact (high _ (g.hit_degree tg r2 pk false)).pair (high _ (g.hit_degree tg r2 pk true))

theorem secure (roster : Roster (Regular n) M B)
    (ok : Margins n k R Q J c d) :
    Reliable d M B (fun A => g.protectedOK A c) (checks k D R J) := by
  have flow := Reliable.range (blocks R J) _ (fun _ tg =>
    Reliable.range 2 _ (fun _ r2 => Reliable.range k _ (fun _ ak =>
    Reliable.range k _ (fun _ ik => Reliable.range k _ (fun _ jk =>
      g.flow_safe roster ok tg r2 ak ik jk)))))
  have free := Reliable.range (blocks R J) _ (fun _ tg =>
    Reliable.range 2 _ (fun _ r2 => Reliable.range (k*D*(k*D)) _ (fun _ hi =>
      g.free_safe roster ok tg r2 (square_inside hi))))
  refine (flow.pair free).mono ?_
  intro A e
  constructor
  · intro t r a i j tg r2 ak ik jk
    exact e.1 t tg r r2 a ak i ik j jk
  intro t r p tg r2 pk side
  have yes := e.2 t tg r r2 (coord (k*D) p) (coord_lt pk)
  rw [coord_eq pk] at yes
  cases side
  · exact yes.1
  exact yes.2

#print axioms secure
end Ticket.Fold.Guide

