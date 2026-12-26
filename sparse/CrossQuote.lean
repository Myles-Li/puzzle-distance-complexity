-- 将层次正超额、空槽损失和逐盘定位票价相加，再接入已证明的真实求解器。
import sparse.CrossCaps
import sparse.CrossStock
namespace Ticket.Fold.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch
variable {n N i j M k b R s J Q L a d r t u x y h c D : Nat} {p q : Cell}
    {U V : Cell → Prop} {A : Board}
variable (g : Guide n k b R s Q J D)
variable (f : Pieces (k*D) h)
variable {H v K l P w : Nat} {B : Nat → Board}
open ExactShift

noncomputable def invoice (A : Board) :=
  g.atlas.bill (g.offers A) f n s (g.setup A) (g.finish A)

noncomputable def onlyReal (A : Board) (post : Bool) (i : Nat) :=
  fees (g.tree f A post) i (f.extent (blocks R J) i)
def weight (n s : Nat) := total (h+1) (f.allowance (2*s*D) n)
def byLayer (n s : Nat) (w : Nat → Nat) :=
  total (h+1) (fun i => f.allowance (2*s*D) n i*w i)

noncomputable def actual (A : Board) :=
  byLayer f n s (g.onlyReal f A false) + byLayer f n s (g.onlyReal f A true) +
  2*g.onlyReal f A false 0*weight f n s

def price (R J v i : Nat) := f.extent (blocks R J) i*(v*f.side i)
def realAverage (n s R J v : Nat) :=
  byLayer f n s (price f R J v) + byLayer f n s (price f R J v) +
  2*price f R J v 0*weight f n s

def overhead (n b R s Q : Nat) :=
  2*fixedCost n k b R s Q + 4*(2*(n*n-quota k R Q))*weight f n s

theorem fee_split (board : IsBoard n A) (post : Bool) (ih : i≤h) :
    fees (g.tree f A post) i (f.extent (blocks R J) i+1) ≤
      g.onlyReal f A post i + 2*(n*n-quota k R Q) := by
  rw [fees,total]
  exact Nat.add_le_add (Nat.le_refl _) (g.unused f post ih board)

theorem bound_layer (board : IsBoard n A) (post : Bool) :
    (g.atlas.grid (g.offers A) f n s (n*n) post).budget ≤
    byLayer f n s (g.onlyReal f A post) + 2*(n*n-quota k R Q)*weight f n s := by
  rw [byLayer,weight,←total_mul,←total_add]
  apply total_mono
  intro i ih
  dsimp only [Atlas.grid]
  rw [Nat.mul_comm (2*(_-_)),←Nat.mul_add]
  exact Nat.mul_le_mul_left _ (g.fee_split f board post (Nat.le_of_lt_succ ih))

theorem pay (board : IsBoard n A) :
    g.invoice f A ≤ overhead f n b R s Q + g.actual f A := by
  have c := Nat.mul_le_mul_right (weight f n s)
    (Nat.mul_le_mul_left 2 (g.fee_split f board false (Nat.zero_le h)))
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_assoc 2 (2*_)] at c
  have l := Nat.add_le_add (g.setup_bound board) (g.bound_layer f board false)
  have r := Nat.add_le_add (Nat.add_le_add (g.finish_bound board) (g.bound_layer f board true)) c
  refine Nat.le_trans (Nat.add_le_add l r) ?_
  rw [overhead,actual,Nat.mul_assoc 4 (2*_)]
  omega


def regularSet (c x : Nat) (A : Board) := g.protectedOK A c ∧ g.actual f A≤x

theorem direct (align : Aligned f) (prices : RatedLine.Cross.Sizes k (thinSize k b) b a H J c)
    (width : (Q/J+1)*R≤K) (ok : g.regularSet f c x A) (board : IsBoard n A) :
    Rated.Mixed.Certified n A ((overhead f n b R s Q + x)+routing n k b R s Q J a H K) := by
  have inv := Nat.le_trans (g.pay f board) (Nat.add_le_add_left ok.2 (overhead f n b R s Q))
  exact certified g.z g.sq f align _ prices width (g.enough ok.1) (g.capacity f false board ok.1)
    (g.capacity f true board ok.1) (g.valid board) inv

theorem run (align : Aligned f) (prices : RatedLine.Cross.Sizes k (thinSize k b) b a H J c)
    (width : (Q/J+1)*R≤K) (ok : g.regularSet f c x A)
    (cost : 9000000*((overhead f n b R s Q+x)+routing n k b R s Q J a H K)≤y)
    (sol : SlideCore.Solvable n A p) :
    Run n A id p (corner n) (md n A p+y) := by
  have proof := g.direct f align prices width ok (of_sol sol.choose_spec)
  exact (proof.solve sol).weaken (Nat.add_le_add_left cost _)

#print axioms pay
#print axioms run
end Ticket.Fold.Guide

