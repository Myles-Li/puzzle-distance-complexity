-- 逐层区分真实键超额和虚键超额。虚键和基准位置费用只收确定性价格。
import sparse.AverageResult
namespace Ticket.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch ExactShift RatedLine
open SampleFlux (Cut Roster Test accept opt legal_md rawMD wins opt_le weighted readers)
variable {n N i j M k b R s J W L a d r t u x y h c D H : Nat}
    {A : Board} {B : Nat → Board} {p : Cell}
variable (g : Guide n k b R s J W) (f : Pieces k h)

noncomputable def onlyReal (A : Board) (post : Bool) (i : Nat) :=
  fees (g.tree f A post) i (f.extent (bursts R J) i)
def weight (n b : Nat) := total (h+1) (f.allowance b n)
def byLayer (n b : Nat) (w : Nat → Nat) :=
  total (h+1) (fun i => f.allowance b n i*w i)

noncomputable def actual (A : Board) :=
  byLayer f n b (g.onlyReal f A false) + byLayer f n b (g.onlyReal f A true) +
  2*g.onlyReal f A false 0*weight f n b

def price (R J D i : Nat) := f.extent (bursts R J) i*(D*f.side i)
def realAverage (n b R J D : Nat) :=
  byLayer f n b (price f R J D) + byLayer f n b (price f R J D) +
  2*price f R J D 0*weight f n b

def overhead (n b R s J W : Nat) :=
  2*fixedCost n k b R s J W + 4*(2*(n*n-quota k R J W))*weight f n b

theorem fee_split (board : IsBoard n A) (post : Bool) (ih : i≤h) :
    fees (g.tree f A post) i (f.extent (bursts R J) i+1) ≤
      g.onlyReal f A post i + 2*(n*n-quota k R J W) := by
  rw [fees,total]
  exact Nat.add_le_add (Nat.le_refl _) (g.unused f post ih board)

theorem bound_layer (board : IsBoard n A) (post : Bool) :
    ((g.offers A).grid g.z.setup.full f n b (n*n) post).budget ≤
    byLayer f n b (g.onlyReal f A post) + 2*(n*n-quota k R J W)*weight f n b := by
  rw [byLayer,weight,←total_mul,←total_add]
  apply total_mono
  intro i ih
  dsimp only [Offers.grid]
  rw [Nat.mul_comm (2*(_-_)),←Nat.mul_add]
  exact Nat.mul_le_mul_left _ (g.fee_split f board post (Nat.le_of_lt_succ ih))

theorem pay (board : IsBoard n A) :
    g.invoice f A ≤ overhead f n b R s J W + g.actual f A := by
  have c := Nat.mul_le_mul_right (weight f n b)
    (Nat.mul_le_mul_left 2 (g.fee_split f board false (Nat.zero_le h)))
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_assoc 2 (2*_)] at c
  have l := Nat.add_le_add (g.setup_bound board) (g.bound_layer f board false)
  have r := Nat.add_le_add (Nat.add_le_add (g.finish_bound board) (g.bound_layer f board true)) c
  refine Nat.le_trans (Nat.add_le_add l r) ?_
  rw [overhead,actual,Nat.mul_assoc 4 (2*_)]
  omega

theorem real_cost (roster : Roster (Regular n) M B) (dw : W≤D*D) (post : Bool)
    (ih : i≤h) :
    Mean M B (fun A => g.onlyReal f A post i) (price f R J D i) := by
  unfold Mean onlyReal fees price
  rw [transpose M _ (fun a j => overflow (g.tree f (B a) post) i j),
    Nat.mul_left_comm M (f.extent _ i),←total_const (f.extent _ i) _]
  exact total_mono _ (fun _ l => g.real_mean f roster dw post ih l)

theorem budget (roster : Roster (Regular n) M B) (dw : W≤D*D) :
    Mean M B (g.actual f) (realAverage f n b R J D) := by
  have step (v : Bool) : Mean M B (fun A => byLayer f n b (g.onlyReal f A v))
      (byLayer f n b (price f R J D)) :=
    Mean.sum (h+1) (fun i A => f.allowance b n i*g.onlyReal f A v i)
      (fun i => f.allowance b n i*price f R J D i)
      (fun i hi => Mean.scale _ (g.real_cost f roster dw v (Nat.le_of_lt_succ hi)))
  exact ((step false).add (step true)).add
    (((g.real_cost f roster dw false (Nat.zero_le h)).scale 2).scaleR (weight f n b))

#print axioms pay
#print axioms budget
end Ticket.Guide
