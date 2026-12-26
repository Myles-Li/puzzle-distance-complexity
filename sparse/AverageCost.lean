-- 对非负整数费用按全排列均摊。先估平均值，避免聚合偏差后再次损失整体因子。
import sparse.RegionAverage
namespace Ticket
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch ExactShift
open SampleFlux (Cut Roster)
variable {n N i j M k b R s J W L a d r t u x y h c D : Nat} {p q : Cell}
    {A : Board} {B : Nat → Board}

def Mean (M : Nat) (B : Nat → Board) (p : Board → Nat) (v : Nat) :=
  total M (fun i => p (B i)) ≤ M*v

namespace Mean
variable {p q : Board → Nat}
theorem add (e : Mean M B p x) (d : Mean M B q y) :
    Mean M B (fun A => p A+q A) (x+y) := by
  unfold Mean;rw [total_add,Nat.mul_add];exact Nat.add_le_add e d

theorem scale (w : Nat) (e : Mean M B p x) :
    Mean M B (fun A => w*p A) (w*x) := by
  unfold Mean;rw [total_mul,Nat.mul_left_comm M];exact Nat.mul_le_mul_left w e

theorem scaleR (w : Nat) (e : Mean M B p x) :
    Mean M B (fun A => p A*w) (x*w) := by
  simpa only [Nat.mul_comm w] using e.scale w

theorem sum (e : Nat) (p : Nat → Board → Nat) (q : Nat → Nat)
    (cost : ∀ i, i<e → Mean M B (p i) (q i)) :
    Mean M B (fun A => total e (fun i => p i A)) (total e q) := by
  unfold Mean
  rw [transpose M e (fun i j => p j (B i)),←total_mul]
  exact total_mono _ cost

theorem constant (e : ∀ i, i<M → p (B i)≤x) : Mean M B p x := by
  unfold Mean;rw [←total_const M x];exact total_mono _ e
end Mean

namespace Guide
variable (g : Guide n k b R s J W) (f : Pieces k h)

def layers (n b R J W D : Nat) :=
  total (h+1) (fun i => f.allowance b n i * feeBound f R J n W D i)
def meanBill (n b R J W D : Nat) :=
  let base := fixedCost n k b R s J W + layers f n b R J W D
  base+(base+2*feeBound f R J n W D 0 * total (h+1) (f.allowance b n))

noncomputable def invoice (A : Board) :=
  (g.offers A).bill g.z.setup.full f n b (g.setup A) (g.finish A)

theorem layer_fee (roster : Roster (Regular n) M B) (dw : W≤D*D) (post : Bool) :
    Mean M B (fun A => ((g.offers A).grid g.z.setup.full f n b (n*n) post).budget)
      (layers f n b R J W D) := by
  refine Mean.sum (h+1)
    (fun i A => f.allowance b n i*fees (g.tree f A post) i (f.extent (bursts R J) i+1))
    (fun i => f.allowance b n i * feeBound f R J n W D i) ?_
  intro i hi
  exact Mean.scale _ (g.mean_fee f roster dw post (Nat.le_of_lt_succ hi))

theorem invoice_fee (roster : Roster (Regular n) M B) (dw : W≤D*D) :
    Mean M B (g.invoice f) (meanBill (s:=s) f n b R J W D) := by
  have pre : Mean M B (fun A => total (n*n) (g.setup A)) (fixedCost n k b R s J W) :=
    Mean.constant (fun i h => g.setup_bound (roster.ok i h).board)
  have post : Mean M B (fun A => total (n*n) (g.finish A)) (fixedCost n k b R s J W) :=
    Mean.constant (fun i h => g.finish_bound (roster.ok i h).board)
  have extra : Mean M B (fun A => fees (g.tree f A false) 0 (f.extent (bursts R J) 0+1))
      (feeBound f R J n W D 0) := g.mean_fee f roster dw false (Nat.zero_le h)
  exact (pre.add (g.layer_fee f roster dw false)).add
    ((post.add (g.layer_fee f roster dw true)).add
      ((extra.scale 2).scaleR (total (h+1) (f.allowance b n))))

#print axioms invoice_fee
end Guide
end Ticket
