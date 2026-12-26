-- 实键正过量的二阶矩估计。粗上界用 D ≥ √W，暂不引入开方算子。
import sparse.RegionCaps
namespace Ticket.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch ExactShift
open SampleFlux (Cut Roster)
variable {n N i j M k b R s J W L a d r t u x y h c D : Nat} {p q : Cell}
    {A : Board} {B : Nat → Board}
variable (g : Guide n k b R s J W) (f : Pieces k h)

theorem normal_le (r2 : r<2) (t : Nat) (post : Bool) (C : Cell → Prop) :
    (g.region post t r W C).center n≤(n*n)*(W*cells k C) := by
  rw [g.hit_region r2 (Nat.le_refl _)]
  have fit := g.z.fit
  rw [←lengths] at fit
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right (W*cells k C) fit)
  unfold seats
  exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm])

theorem variance (r2 : r<2) (t : Nat) (post : Bool) (ih : i≤h) (pk : inside (f.row i) p)
    (dw : W≤D*D) :
    (n*n)*(g.region post t r W (f.members i p)).center n≤
      ((n*n)*(D*f.side i))*((n*n)*(D*f.side i)) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (g.normal_le r2 _ _ _)) ?_
  rw [show cells k (f.members i p)=_ from region_cells f ih pk]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ dw))) ?_
  exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm])

theorem scaled {a b c d n : Nat} (lo : a≤b) (hi : c≤n*d) :
    n*(a-d)≤SampleFlux.gap (n*b) c := by
  by_cases e : a≤d
  · rw [Nat.sub_eq_zero_of_le e,Nat.mul_zero];exact Nat.zero_le _
  have t := Nat.mul_le_mul_left n lo
  have s : n*(a-d)+n*d=n*a := by rw [←Nat.mul_add,Nat.sub_add_cancel (by omega)]
  unfold SampleFlux.gap;omega

theorem dev_pays (post : Bool) (ih : i≤h) (tg : t<bursts R J) (r2 : r<2)
    (pk : inside (f.row i) p) (A : Board) :
    (n*n)*overflow (g.tree f A post) i (f.node i t r p) ≤
      (g.region post t r W (f.members i p)).deviation n A := by
  refine scaled (g.asked f post ih tg r2 pk A) (Nat.le_trans (g.normal_le r2 _ _ _) ?_)
  exact Nat.mul_le_mul_left _ (f.actualSeats g.z.setup.full g.z.fit (g.offers A) post ih tg r2 pk)

theorem real_mean (roster : Roster (Regular n) M B) (dw : W≤D*D) (post : Bool)
    (ih : i≤h) (bound : x<f.extent (bursts R J) i) :
    total M (fun a => overflow (g.tree f (B a) post) i x) ≤ M*(D*f.side i) := by
  obtain ⟨t,r,p,tg,r2,pk,rfl⟩ := f.describe g.z.setup.columns ih bound
  have hn : 0<n*n := by have := g.z.numbers.spare;omega
  have dp := Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le g.z.setup.capacity dw)
  have pos := Nat.mul_pos hn (Nat.mul_pos dp (f.size _ ih))
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [←total_mul,Nat.mul_left_comm _ M]
  exact Nat.le_trans (total_mono _ (fun i _ => g.dev_pays f post ih tg r2 pk (B i)))
    (Cut.summed _ roster _ pos (g.variance f r2 t post ih pk dw))

def feeBound (R J n W D i : Nat) :=
  f.extent (bursts R J) i * (D*f.side i) + 2*(n*n-quota k R J W)

theorem mean_fee (roster : Roster (Regular n) M B) (dw : W≤D*D) (post : Bool)
    (ih : i≤h) :
    total M (fun a => fees (g.tree f (B a) post) i (f.extent (bursts R J) i+1)) ≤
      M*feeBound f R J n W D i := by
  unfold fees feeBound
  rw [transpose M _ (fun a j => overflow (g.tree f (B a) post) i j),total,
    Nat.mul_add,Nat.mul_left_comm M (f.extent _ i),←total_const (f.extent _ i) _,
    ←total_const M (2*(n*n-quota k R J W))]
  exact Nat.add_le_add (total_mono _ (fun _ l => g.real_mean f roster dw post ih l))
    (total_mono _ (fun _ l => g.unused f post ih (roster.ok _ l).board))

#print axioms mean_fee
end Ticket.Guide
