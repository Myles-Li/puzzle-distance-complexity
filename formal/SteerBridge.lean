-- SPDX-License-Identifier: MIT
-- 从折叠运输的供给、叶容量和各层费用，逐项导出一张与输入盘无关的矩形清单。
import SteerScreen
set_option maxHeartbeats 2200000
namespace Ticket.Fold.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch
variable {n N i j M k b R s J Q L a d r t u x y h c D : Nat} {p q : Cell}
    {U V : Cell → Prop} {A : Board}
variable (g : Guide n k b R s Q J D)
variable (f : Pieces (k*D) h)
variable {H v K l P w : Nat} {B : Nat → Board}
open ExactShift

open SampleFlux (Roster)

theorem screenFlow 
    (ok : Margins n k R Q J c d)
    (tg : t<blocks R J) (r2 : r<2) (ak : a<k) (ik : i<k) (jk : j<k) :
    Screen n d (g.flow t r a i j c) 2 := by
  have high : 3*((n*n)*(c+d))≤supplyMean k R Q (g.amount t) :=
    Nat.le_trans ok.supply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (divide_mono (by decide : 0<2) (width_bound g.z.setup.stages R Q t).1))))
  have pos := Nat.mul_pos (show 0<3 by decide)
    (Nat.mul_pos (show 0<n*n by have := g.z.numbers.spare;omega)
      (show 0<c+d by have := ok.positive;omega))
  have low (q : SampleFlux.Cut) (eq : q.center n=supplyMean k R Q (g.amount t)) :
      Screen n d (fun A => c≤q.count n A) 1 :=
    Screen.low q (fun _ _ roster => Reliable.few roster q (by rw [eq];exact Nat.lt_of_lt_of_le pos high)
      (by rw [eq];exact high))
  exact (low _ (g.hit_H tg r2 ak ik jk)).pair (low _ (g.hit_V tg r2 ak ik jk))

theorem screenFree 
    (ok : Margins n k R Q J c d)
    (tg : t<blocks R J) (r2 : r<2) {p : Cell} (pk : inside (k*D) p) :
    Screen n d (g.free t r p) 2 := by
  have low := g.amount_low ok t
  have v := ok.positive
  have full : quota k R Q≤n*n := by rw [lengths];exact g.z.fit
  have price : 4*(g.amount t/2*quota k R Q) ≤ 3*((n*n)*(g.amount t-3*d+1)) := by
    rw [←Nat.mul_assoc,Nat.mul_left_comm 3,Nat.mul_comm (n*n)]
    exact Nat.mul_le_mul (by omega) full
  have high (q : SampleFlux.Cut) (eq : q.center n=g.amount t/2*quota k R Q) :
      Screen n d (fun A => q.count n A≤g.amount t) 1 :=
    Screen.high q (fun _ _ roster => Reliable.many roster q (by rw [eq];exact Nat.mul_pos (by omega) g.z.setup.pos)
      (by rw [eq];exact price) (by omega))
  exact (high _ (g.hit_degree tg r2 pk false)).pair (high _ (g.hit_degree tg r2 pk true))

theorem screenSecure 
    (ok : Margins n k R Q J c d) :
    Screen n d (fun A => g.protectedOK A c) (checks k D R J) := by
  have flow := Screen.range (blocks R J) _ (fun _ tg =>
    Screen.range 2 _ (fun _ r2 => Screen.range k _ (fun _ ak =>
    Screen.range k _ (fun _ ik => Screen.range k _ (fun _ jk =>
      g.screenFlow ok tg r2 ak ik jk)))))
  have free := Screen.range (blocks R J) _ (fun _ tg =>
    Screen.range 2 _ (fun _ r2 => Screen.range (k*D*(k*D)) _ (fun _ hi =>
      g.screenFree ok tg r2 (square_inside hi))))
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

theorem screenKey  (ok : Margins n k R Q J c d)
    (dw : Q/J+1≤v*w) (post : Bool)
    (ih : i≤h) (bound : x<f.extent (blocks R J) i) :
    Screen n d (fun A => overflow (g.tree f A post) i x ≤ (v+w*d)*f.side i) 1 := by
  obtain ⟨t,r,p,tg,r2,pk,rfl⟩ := f.describe (Nat.mul_pos g.z.setup.rows g.atlas.pos) ih bound
  let q := g.region post t r (g.amount t) (f.members i p)
  let cap := g.amount t*cells (k*D) (f.members i p)
  have eq : q.center n=quota k R Q * cap := by
    dsimp only [q,cap]
    rw [g.hit_region tg r2 (Nat.le_refl _),Nat.mul_comm (g.amount t),Nat.mul_assoc]
  have ge : 0<q.center n := by
    rw [eq]
    dsimp only [cap]
    rw [show cells (k*D) (f.members i p)=_ from region_cells f ih pk]
    exact Nat.mul_pos g.z.setup.pos (Nat.mul_pos (by have := g.amount_low ok t;have := ok.positive;omega)
      (Nat.mul_pos (f.size _ ih) (f.size _ ih)))
  have normal : q.center n≤n*n*cap := by
    rw [eq,lengths];exact Nat.mul_le_mul_right _ g.z.fit
  have high : q.center n ≤ n*n*((v*f.side i)*(w*f.side i)) := by
    refine Nat.le_trans normal (Nat.mul_le_mul_left _ ?_)
    dsimp only [cap]
    rw [show cells (k*D) (f.members i p)=_ from region_cells f ih pk]
    have small : g.amount t≤v*w := Nat.le_trans (width_bound g.z.setup.stages R Q _).2 dw
    refine Nat.le_trans (Nat.mul_le_mul_right _ small) (Nat.le_of_eq ?_)
    ac_rfl
  refine (Screen.high q (fun _ _ roster => drift (d:=d) roster q ge normal high)).mono ?_
  intro A test
  have z := Nat.le_trans (g.asked f post ih tg r2 pk A) test
  have a : cap≤total (n*n) (places (g.tree f A post) i (f.node i t r p)) :=
    g.atlas.actual g.z.fit (g.offers A) post f ih tg r2 pk
  have := Nat.zero_le (v*f.side i)
  have := Nat.zero_le (w*f.side i*d)
  unfold overflow
  rw [Nat.add_mul,Nat.mul_right_comm w]
  omega

theorem screenFee  (ok : Margins n k R Q J c d)
    (dw : Q/J+1≤v*w) (post : Bool)
    (ih : i≤h) (bound : f.extent (blocks R J) i≤P) :
    Screen n d (fun A => g.onlyReal f A post i ≤ price f R J (v+w*d) i) P := by
  have h := Screen.range (f.extent (blocks R J) i) _ (fun x hx =>
    g.screenKey f ok dw post ih hx)
  have c : f.extent (blocks R J) i*1≤P := by omega
  refine Screen.raise (Screen.mono (Q:=fun A => g.onlyReal f A post i≤price f R J (v+w*d) i)
    h ?_) c
  intro A good
  rw [price,←total_const (f.extent _ i) ((v+w*d)*f.side i)]
  exact total_mono _ good

theorem screenZone  (ok : Margins n k R Q J c d)
    (dw : Q/J+1≤v*w) (bound : ∀ i, i≤h → f.extent (blocks R J) i≤P) :
    Screen n d (g.safeZone f (v+w*d)) ((h+1)*(P+P)) := by
  have side (i : Nat) (ih : i<h+1) (post : Bool) :=
    g.screenFee f ok dw post (Nat.le_of_lt_succ ih) (bound _ (Nat.le_of_lt_succ ih))
  exact Screen.range (h+1) _ (fun i ih => (side i ih false).pair (side i ih true))

theorem screenAll  (ok : Margins n k R Q J c d)
    (dw : Q/J+1≤v*w) (bound : ∀ i, i≤h → f.extent (blocks R J) i≤P)
    (limit : realAverage f n s R J (v+w*d)≤x) :
    Screen n d (g.regularSet f c x) (checks k D R J + (h+1)*(P+P)) := by
  refine ((g.screenSecure ok).pair (g.screenZone f ok dw bound)).mono ?_
  exact fun _ e => ⟨e.1,Nat.le_trans (g.paid f e.2) limit⟩


#print axioms screenSecure
#print axioms screenFee
#print axioms screenAll
end Ticket.Fold.Guide
