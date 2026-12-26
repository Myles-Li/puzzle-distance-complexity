-- 实际槽恰按起点端位次的排列选择。相继两件的转接预付一次，供以后按欧拉次序核销。
import sparse.CrossEdge
namespace Rated.Mixed.Trip
open SlideCore SharedGrid SharedLine.Spot TimedDrain RatedLine Packing
open SharedLine (total total_change total_mono total_const total_reverse total_add)
variable {k b R s d i j t r u v x y l a c n N P Q J h H sup cap : Nat}
    {q : Mesh k b R s} {w : Trip k R N P} {F : Dest} {f : Nat → Cell} {A : Board}

def shift (R : Dest) (j : Nat) := if j=0 then 0 else R (j-1)
def lagCost (w : Trip k R N P) (b s n j : Nat) :=
  if j=0 then 2*n else dist (w.U b s (j-1)) (w.T b s j)
def damage (k b R s Q i : Nat) := seatFee k b i + spill k b R s Q i
def EH (F : Dest) (k b R s Q j : Nat) := damage k b R s Q (F (rev (seats k R Q) j))
def EV (F : Dest) (w : Trip k R N P) (b s n Q j : Nat) :=
  lagCost w b s n j + shift (fun i => damage k b R s Q (F i)) j
def allSpill (k b R s Q : Nat) := edgeTotal k b R Q + (seats k R Q-localCount k R s Q)*(2*b)

theorem full_cost (u : Assignment (seats k R Q) F) (b s : Nat) :
    total (seats k R Q) (fun j => damage k b R s Q (F j))≤allSpill k b R s Q := by
  unfold damage
  rw [total_add]
  exact Nat.add_le_add (seat_fee_total u b) (spill_charge u b s)

theorem piece_cost (k b R s Q i : Nat) : damage k b R s Q i≤4*b := by
  unfold damage seatFee boxFee edgeFee spill
  split <;>split <;>split <;>omega

theorem shift_cost (R : Dest) (N : Nat) : total N (shift R) ≤ total N R := by
  have e : total (N+1) (shift R)=total N R := by
    induction N with
    | zero => simp [shift,total]
    | succ N ih =>
      rw [total,ih,show shift R (N+1) = R N by simp [shift]]
      rfl
  rw [total] at e
  omega

theorem totalH (u : Assignment (seats k R Q) F) (b s : Nat) :
    total (seats k R Q) (EH F k b R s Q) ≤ allSpill k b R s Q := by
  have e := total_reverse (seats k R Q) (fun i => damage k b R s Q (F i))
  exact Nat.le_trans (Nat.le_of_eq e) (full_cost u b s)
theorem totalV (u : Assignment (seats k R Q) F) (w : Trip k R (seats k R Q) P)
    (b s n : Nat) :
    total (seats k R Q) (EV F w b s n Q) ≤
      total (seats k R Q) (lagCost w b s n)+allSpill k b R s Q := by
  unfold EV
  rw [total_add]
  exact Nat.add_le_add (Nat.le_refl _) (Nat.le_trans (shift_cost _ _) (full_cost u b s))

def bind (q : Mesh k b R s) (pool : Pool (b-4) R s Q) (fit : k*b<n)
    (w : Trip k R (seats k R Q) P) (u : Assignment (seats k R Q) F)
    (src : ∀ j, j<seats k R Q → w.U b s j=flatRef k b R s (F j)) :
    Packing w n b s q where
  slots := placed q pool u
  lossH := EH F k b R s Q
  lossV := EV F w b s n Q
  oldH := fun _ => 0
  oldV := lagCost w b s n
  capH := fun _ _ => piece_cost _ _ _ _ _ _
  capV := by
    intro j _
    unfold EV shift
    split
    · omega
    have := piece_cost k b R s Q (F (j-1))
    dsimp only
    omega
  fits := fit
  avoids := secured q pool u
  source := by
    intro j hj i
    rw [src _ hj,draw_chair q pool u _ hj,EH,rev_pair hj]
    exact Nat.le_trans (flat_chair pool q _ (u.1 _ hj))
      (Nat.add_le_add_right (show 2*s+8≤nearPrice s by unfold nearPrice;omega) _)
  dest := by
    intro j hj i
    unfold EV lagCost shift
    by_cases e : j=0
    · rw [if_pos e,if_pos e]
      have valid := w.valid j hj
      have small := q.ref valid.2.1 (stamp_lt k (w.arc j).dst (Arc.bounds valid (w.seq (w.time j))).2.1)
      have inT : inside n (w.T b s j) :=
        ⟨Nat.lt_trans small.1 fit,Nat.lt_trans small.2 fit⟩
      have pos := (placed q pool u).good (w.plot q i) fit
      have atJ := pos.valid j (by unfold supportSize;omega)
      have high := Freight.dist_cap inT atJ
      omega
    rw [if_neg e,if_neg e]
    have low : j-1<seats k R Q := by omega
    have pos := flat_chair pool q (w.plot q i) (u.1 _ low)
    rw [←src _ low,←draw_chair (n:=n) q pool u _ low,show j-1+1=j by omega] at pos
    have h := triangle (w.T b s j) (w.U b s (j-1)) ((placed q pool u).draw (w.plot q i) n j)
    rw [dist_symm (w.T b s j) (w.U b s (j-1))] at h
    dsimp only [nearPrice,damage]
    omega

#print axioms bind
#print axioms totalV
end Rated.Mixed.Trip


