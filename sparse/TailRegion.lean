-- 实键费用直接按全部二分之一尾事件合并。各级各键同时满足，得到指数小的异常集。
import sparse.TailStep
import sparse.TypicalResult
namespace Ticket
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch ExactShift RatedLine
open SampleFlux (Cut Roster Test accept opt legal_md rawMD wins opt_le weighted readers)
variable {n N i j M k b R s J W L a d r t u x y h c D H l v G : Nat}
    {A : Board} {B : Nat → Board} {p : Cell}

theorem Reliable.drift (roster : Roster (Regular n) M B) (q : Cut)
    (pos : 0<q.center n) (base : q.center n≤n*n*c) (secure : q.center n≤n*n*(D*D)) :
    Reliable d M B (fun A => q.count n A ≤ c+D*(d+1)) 1 := by
  unfold Reliable
  rw [Nat.mul_one]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (total_mono _ ?_))
    (SampleFlux.many_up (SampleFlux.observed roster q.dst) (f:=q.srcBits n) (u:=q.u n)
      rfl pos base secure d)
  intro i _
  change indicator (¬q.count n (B i)≤_)≤SampleFlux.right _ (q.count n (B i))
  unfold SampleFlux.right indicator;split <;>split <;>omega

namespace Guide
variable (g : Guide n k b R s J W) (f : Pieces k h)

theorem weight_pos (r2 : r<2) (t : Nat) (post : Bool) (ih : i≤h) (pk : inside (f.row i) p) :
    0<(g.region post t r W (f.members i p)).center n := by
  rw [g.hit_region r2 (Nat.le_refl W),show cells k (f.members i p)=_ from region_cells f ih pk]
  have e : R*R*W*(quantity R J W*(k*k))=W*quota k R J W := by
    unfold quota seats
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [e]
  exact Nat.mul_pos (Nat.mul_pos g.z.setup.capacity g.z.numbers.pos)
    (Nat.mul_pos (f.size _ ih) (f.size _ ih))

theorem key_safe (roster : Roster (Regular n) M B) (dw : W≤D*D) (post : Bool)
    (ih : i≤h) (bound : x<f.extent (bursts R J) i) :
    Reliable d M B (fun A => overflow (g.tree f A post) i x ≤ (D*f.side i)*(d+1)) 1 := by
  obtain ⟨t,r,p,tg,r2,pk,rfl⟩ := f.describe g.z.setup.columns ih bound
  have normal := g.normal_le r2 t post (f.members i p)
  have high : (g.region post t r W (f.members i p)).center n ≤ n*n*((D*f.side i)*(D*f.side i)) := by
    refine Nat.le_trans normal (Nat.mul_le_mul_left _ ?_)
    rw [show cells k (f.members i p)=_ from region_cells f ih pk]
    refine Nat.le_trans (Nat.mul_le_mul_right _ dw) (Nat.le_of_eq ?_)
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  refine (Reliable.drift (d:=d) roster _ (g.weight_pos f r2 t post ih pk) normal high).mono ?_
  intro A test
  have z := Nat.le_trans (g.asked f post ih tg r2 pk A) test
  have a : W*cells k (f.members i p)≤
      total (n*n) (places (g.tree f A post) i (f.node i t r p)) :=
    f.actualSeats g.z.setup.full g.z.fit (g.offers A) post ih tg r2 pk
  unfold overflow
  have := Nat.zero_le ((D*f.side i)*(d+1))
  omega

theorem fee_safe (roster : Roster (Regular n) M B) (dw : W≤D*D) (post : Bool)
    (ih : i≤h) (bound : f.extent (bursts R J) i≤G) :
    Reliable d M B (fun A => g.onlyReal f A post i ≤ (d+1)*price f R J D i) G := by
  have h := Reliable.range (f.extent (bursts R J) i) _ (fun x hx =>
    g.key_safe (d:=d) f roster dw post ih hx)
  have c : f.extent (bursts R J) i*1≤G := by omega
  refine Nat.le_trans (Reliable.mono (Q:=fun A => g.onlyReal f A post i≤(d+1)*price f R J D i) h ?_) (Nat.mul_le_mul_left _ c)
  intro A good
  rw [price,Nat.mul_left_comm (d+1),Nat.mul_comm (d+1)]
  rw [←total_const (f.extent _ i) ((D*f.side i)*(d+1))]
  exact total_mono _ good

#print axioms fee_safe
end Guide
end Ticket
