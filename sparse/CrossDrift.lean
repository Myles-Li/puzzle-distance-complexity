-- 所有层使用同一个宽度界 v*w。层边长同时乘入初始偏差和每次减半的步长。
import sparse.CrossSecure
namespace Ticket.Fold.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch
variable {n N i j M k b R s J Q L a d r t u x y h c D : Nat} {p q : Cell}
    {U V : Cell → Prop} {A : Board}
variable (g : Guide n k b R s Q J D)
variable (f : Pieces (k*D) h)
variable {H v K l P w : Nat} {B : Nat → Board}
open ExactShift

open SampleFlux (Roster)

theorem drift (roster : Roster (Regular n) M B) (q : SampleFlux.Cut)
    (pos : 0<q.center n) (base : q.center n≤n*n*c) (secure : q.center n≤n*n*(v*w)) :
    Reliable d M B (fun A => q.count n A ≤ c+v+w*d) 1 := by
  unfold Reliable
  rw [Nat.mul_one]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (total_mono _ ?_))
    (SampleFlux.successive_halves (SampleFlux.observed roster q.dst) (f:=q.srcBits n) (u:=q.u n)
      rfl pos base secure d)
  intro i _
  change indicator (¬q.count n (B i)≤_)≤SampleFlux.right _ (q.count n (B i))
  unfold SampleFlux.right indicator;split <;>split <;>omega

theorem key_safe (roster : Roster (Regular n) M B) (ok : Margins n k R Q J c d)
    (dw : Q/J+1≤v*w) (post : Bool)
    (ih : i≤h) (bound : x<f.extent (blocks R J) i) :
    Reliable d M B (fun A => overflow (g.tree f A post) i x ≤ (v+w*d)*f.side i) 1 := by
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
  refine (drift (d:=d) roster q ge normal high).mono ?_
  intro A test
  have z := Nat.le_trans (g.asked f post ih tg r2 pk A) test
  have a : cap≤total (n*n) (places (g.tree f A post) i (f.node i t r p)) :=
    g.atlas.actual g.z.fit (g.offers A) post f ih tg r2 pk
  have := Nat.zero_le (v*f.side i)
  have := Nat.zero_le (w*f.side i*d)
  unfold overflow
  rw [Nat.add_mul,Nat.mul_right_comm w]
  omega

theorem fee_safe (roster : Roster (Regular n) M B) (ok : Margins n k R Q J c d)
    (dw : Q/J+1≤v*w) (post : Bool)
    (ih : i≤h) (bound : f.extent (blocks R J) i≤P) :
    Reliable d M B (fun A => g.onlyReal f A post i ≤ price f R J (v+w*d) i) P := by
  have h := Reliable.range (f.extent (blocks R J) i) _ (fun x hx =>
    g.key_safe f roster ok dw post ih hx)
  have c : f.extent (blocks R J) i*1≤P := by omega
  refine Nat.le_trans (Reliable.mono (Q:=fun A => g.onlyReal f A post i≤price f R J (v+w*d) i)
    h ?_) (Nat.mul_le_mul_left _ c)
  intro A good
  rw [price,←total_const (f.extent _ i) ((v+w*d)*f.side i)]
  exact total_mono _ good

#print axioms fee_safe
end Ticket.Fold.Guide

