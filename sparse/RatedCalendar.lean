-- 汇总同一组线路的全部时段。只需各期限时窗口表、新旧槽分档与本期残量上界。
import sparse.RatedLedger
namespace RatedLine
open TimedDrain
open SharedLine (Spot total total_mono total_add total_mul total_const total_change total_reverse
  zero_total transpose one_cell swapSlots)
open SharedLine.Spot
variable {N L a b c x y s0 m w W t q : Nat} {s : Spec} {d : Dest}
  {S : Rated.Rate} {cheap stock : Nat} {recent exc : Dest}

inductive Calendar (s : Spec) (d : Dest) (S : Rated.Rate)
    (recent exc : Dest) (cheap W stock : Nat) : Nat → Nat → Prop where
  | nil : Calendar s d S recent exc cheap W stock 0 0
  | next {a b r : Nat} (prev : Calendar s d S recent exc cheap W stock a r)
      (ep : Epoch s d S recent exc cheap W stock a b) :
      Calendar s d S recent exc cheap W stock (a+b) (r+1)

def allowance (N p cheap W stock : Nat) (recent exc : Dest) :=
  (1+W)*total N recent + p*(cheap*(p*stock) + total N exc)

theorem calendar_bound (per : Intervals s d N L)
    (c : Calendar s d S recent exc cheap W stock N m) :
    total N (fee s d N S) ≤ allowance N m cheap W stock recent exc := by
  suffices ∀ a r, Calendar s d S recent exc cheap W stock a r → a≤N → r≤m →
      inventory s d a ≤ r*stock ∧
      total a (fee s d N S) ≤ (1+W)*total a recent + r*(cheap*(m*stock)+total N exc) by
    exact (this N m c (Nat.le_refl _) (Nat.le_refl _)).2
  intro a r h
  induction h with
  | nil =>
    intro _ _
    simp [inventory,total]
  | @next a b r _ ep ih =>
    intro ab rm
    obtain ⟨iq,old⟩ := ih (by omega) (by omega)
    have bound := epoch_bound (per.ord N (Nat.le_refl _)) ab ep
    have lim := Nat.mul_le_mul_left cheap
      (Nat.le_trans iq (Nat.mul_le_mul_right stock (show r≤m by omega)))
    constructor
    · rw [Nat.succ_mul]
      exact Nat.le_trans (add_inventory per ab) (Nat.add_le_add iq ep.remains)
    · have e : total (a+b) (fee s d N S)=total a (fee s d N S) + span a b (fee s d N S) :=
        prefix_total _ _ _
      have f : total (a+b) recent=total a recent + span a b recent := prefix_total _ _ _
      rw [e,f,Nat.mul_add (1+W),Nat.succ_mul]
      omega

#print axioms calendar_bound
end RatedLine

namespace Rated
open SlideCore RatedLine SharedLine.Spot TimedDrain
open SharedLine (Spot total total_mono total_add total_mul total_const total_change total_reverse)
open SlideNet (gapCross nCross stepPrice straight)

variable {n N H V t m : Nat} {safe : Cell → Prop}
  {sh sv s : Spec} {dh dv d : Nat → Nat} {G : Nat → Stage} {extra : Nat → Nat}
  {A B C D : Board} {p q : Cell} {F : Nat → Cell}

def vRates (G : Nat → Stage) : Rate := fun t q => (G t).vfee t q
def hRates (N : Nat) (G : Nat → Stage) : Rate := fun a q => (G (N-1-a)).hfee a q

def crossings (s : Spec) (d : Dest) (m : Nat → Map) (t : Nat) :=
  nCross (project (m t)) (s t) (d t)

structure Ledger (s : Spec) (d : Dest) (S : Rate) (N : Nat) where
  recent : Dest
  exc : Dest
  cheap : Nat
  W : Nat
  stock : Nat
  periods : Nat
  cal : Calendar s d S recent exc cheap W stock N periods

def credit {S : Rate} (a : Ledger s d S N) :=
  allowance N a.periods a.cheap a.W a.stock a.recent a.exc

def cross_h (N : Nat) (G : Nat → Stage) (sh : Spec) (dh : Dest) :=
  crossings sh dh (fun a => (G (N-1-a)).h)
def cross_v (G : Nat → Stage) (sv : Spec) (dv : Dest) :=
  crossings sv dv (fun t => (G t).v)

theorem fee_v (G : Nat → Stage) (sv : Spec) (dv : Dest) (t : Nat) :
    vcost N G sv dv t = fee sv dv N (vRates G) t + 10*cross_v G sv dv t := by
  unfold vcost overhead fee vRates cross_v crossings
  dsimp only
  omega

theorem fee_h (G : Nat → Stage) (sh : Spec) (dh : Dest) (t : Nat) :
    hcost N G sh dh t = fee sh dh N (hRates N G) t + 10*cross_h N G sh dh t := by
  unfold hcost overhead fee hRates cross_h crossings
  dsimp only
  omega

theorem v_total (G : Nat → Stage) (sv : Spec) (dv : Dest)
    (c : Ledger sv dv (vRates G) N) (h : Intervals sv dv N V) :
    total N (vcost N G sv dv) ≤ credit c + 10*total N (cross_v G sv dv) := by
  rw [show vcost N G sv dv = fun t => fee sv dv N (vRates G) t + 10*cross_v G sv dv t by
    funext t;exact fee_v G sv dv t,total_add,total_mul]
  exact Nat.add_le_add_right (calendar_bound h c.cal) _

theorem h_total (G : Nat → Stage) (sh : Spec) (dh : Dest)
    (c : Ledger sh dh (hRates N G) N) (h : Intervals sh dh N H) :
    total N (hcost N G sh dh) ≤ credit c + 10*total N (cross_h N G sh dh) := by
  rw [show hcost N G sh dh = fun t => fee sh dh N (hRates N G) t + 10*cross_h N G sh dh t by
    funext t;exact fee_h G sh dh t,total_add,total_mul]
  exact Nat.add_le_add_right (calendar_bound h c.cal) _

def surcharge (v : Ledger sv dv (vRates G) N) (h : Ledger sh dh (hRates N G) N)
    (extra : Nat → Nat) := 2992*(
    credit v + 10*total N (cross_v G sv dv) +
    (credit h + 10*total N (cross_h N G sh dh)) + total N (fun t => (G t).bend)) + total N extra

theorem calendar_run (w : Schedule n N H V safe sh dh sv dv G extra)
    (v : Ledger sv dv (vRates G) N) (h : Ledger sh dh (hRates N G) N)
    (posN : 0<N) (len : N+3≤n*n) (labels : ExactShift.Good n N F)
    (neq : ¬Freight.Covers N F ((G 0).blank 0))
    (sol : Run n A id ((G 0).blank 0) ((G 0).blank 0) m) :
    Run n A id ((G 0).blank 0) ((G 0).blank 0)
      (total N (straight N sh dh sv dv) + surcharge v h extra + 3000000*(
        ExactShift.cost N F (before N G sh dh) +
        ExactShift.cost N (after N G sv dv) (fun i => A (F i)) +
        2*(n*(n*n-N)+n*n))) := by
  have ok := w.mode 0 posN
  have p := h_total G sh dh h ok.horiz.bounds
  have q := v_total G sv dv v ok.vert.bounds
  have r := trip_estimate N sh dh sv dv G extra
  refine (solve w posN len labels neq sol).weaken (Nat.add_le_add_right ?_ _)
  unfold surcharge
  omega

#print axioms calendar_run
end Rated
