-- 只在确定的候选线和保护标签上作规模检验。
import sparse.AverageCover
namespace Ticket.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch ExactShift
open SampleFlux (Cut Roster Test)
variable {n N i j M k b R s J W L a d r t u x y h c D : Nat}
    {A : Board} {B : Nat → Board}

def checks (k R J : Nat) :=
  bursts R J*(2*(k*(k*(k*2)))) + bursts R J*(2*((k*k)*2))

structure Margins (n k R J W c t d : Nat) : Prop where
  posS : 0<supplyMean k R J W
  posD : 0<degreeMean k R J W
  supply : 3*((n*n)*(c+d))≤supplyMean k R J W
  degree : 4*degreeMean k R J W≤3*((n*n)*(t+1))
  enough : t+3*d≤W+1

variable (g : Guide n k b R s J W)
def flow (t r a i j c : Nat) (A : Board) :=
  c≤(g.supplyH t r a i j).count n A ∧ c≤(g.supplyV t r a i j).count n A

def free (t r : Nat) (p : Cell) (A : Board) :=
  (g.guarded false t r p).count n A≤W ∧ (g.guarded true t r p).count n A≤W

theorem flow_safe (roster : Roster (Regular n) M B)
    (ok : Margins n k R J W c u d)
    (t : Nat) (r2 : r<2) (ak : a<k) (ik : i<k) (jk : j<k) :
    Reliable d M B (g.flow t r a i j c) 2 := by
  have low (q : Cut) (eq : q.center n=supplyMean k R J W) :
      Reliable d M B (fun A => c≤q.count n A) 1 :=
    Reliable.few roster q (by rw [eq];exact ok.posS) (by rw [eq];exact ok.supply)
  exact (low _ (g.hit_H r2 ak ik jk t)).pair (low _ (g.hit_V r2 ak ik jk t))

theorem free_safe (roster : Roster (Regular n) M B)
    (ok : Margins n k R J W c u d)
    (t : Nat) (r2 : r<2) {p : Cell} (pk : inside k p) :
    Reliable d M B (g.free t r p) 2 := by
  have high (q : Cut) (eq : q.center n=degreeMean k R J W) :
      Reliable d M B (fun A => q.count n A≤W) 1 :=
    Reliable.many roster q (by rw [eq];exact ok.posD)
      (by rw [eq];exact ok.degree) ok.enough
  exact (high _ (g.hit_degree r2 pk t false)).pair (high _ (g.hit_degree r2 pk t true))

theorem secure (roster : Roster (Regular n) M B)
    (ok : Margins n k R J W c u d) :
    Reliable d M B (fun A => g.protectedOK A c) (checks k R J) := by
  have flow := Reliable.range (bursts R J) _ (fun t _ =>
    Reliable.range 2 _ (fun r r2 => Reliable.range k _ (fun a ak =>
    Reliable.range k _ (fun i ik => Reliable.range k _ (fun j jk =>
      g.flow_safe roster ok t r2 ak ik jk)))))
  have free := Reliable.range (bursts R J) _ (fun t _ =>
    Reliable.range 2 _ (fun r r2 => Reliable.range (k*k) _ (fun i hi =>
      g.free_safe roster ok t r2 (square_inside hi))))
  refine (flow.pair free).mono ?_
  intro A e
  constructor
  · intro t r a i j tg r2 ak ik jk
    exact e.1 t tg r r2 a ak i ik j jk
  intro t r p tg r2 pk side
  have yes := e.2 t tg r r2 (coord k p) (coord_lt pk)
  rw [coord_eq pk] at yes
  cases side
  · exact yes.1
  exact yes.2

#print axioms secure
end Ticket.Guide
