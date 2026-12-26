-- 终态误差中，同期槽借用发车时的车道计距离。异期和在线终态另取一份大箱误差。
import sparse.FrameDock
namespace Rated
open SlideCore SharedGrid RatedLine SharedLine.Spot TimedDrain
open SharedLine (Barrier Banded Spot coord)
variable {D n M N i x y z j l a c d0 u t P k b H h J cap sup : Nat}
    {X d stamp exc : Dest} {p : Spot} {m : Map} {U : Nat → Cell} {safe : Cell → Prop} {S : Rate}

theorem Fleets.endValid (z : Fleets X d N M D) (hj : j<N) :
    0<d j ∧ d j≤M*D := by
  obtain ⟨p,q,r⟩ := z.2.1 _ hj
  exact ⟨Nat.lt_of_lt_of_le p q,r⟩

theorem Dock.cost (finish : Dock n N M D safe X d stamp exc U a c u m) (z : Fleets X d N M D)
    (hj : j<N) (actual : ∃ w, Dock n N M D safe X d stamp exc U a c (stamp j) w)
    (comp : Compatible (plain X) d N (M*D) j p) :
    dist (U j) (m p)≤3*a+slotTax exc p + 2*RatedLine.offset d j p + c*otherTime stamp j p := by
  obtain ⟨w,sw⟩ := actual
  have ej := z.endValid hj
  have same := z.same hj comp
  cases p with
  | wire i =>
    have e : 0<i ∧ i≤M*D := comp.1
    have f := finish.toReach.lipschitz _ _ ej.1 ej.2 e.1 e.2 same.symm
    have g := finish.dock _ hj
    have tri := triangle (U j) (m (wire (d j))) (m (wire i))
    simp only [slotTax,otherTime,RatedLine.offset,coord,Nat.mul_one]
    split at g <;>omega
  | slot q =>
    have hq : q<N := comp.1
    have eq := z.endValid hq
    have f := sw.toReach.lipschitz (d j) (d q) ej.1 ej.2 eq.1 eq.2 same.symm
    have gj := sw.dock j hj
    have gq := sw.dock q hq
    have hk := finish.ready q hq
    have r := triangle (U j) (w (wire (d j))) (w (wire (d q)))
    have s := triangle (U j) (w (wire (d q))) (U q)
    have t := triangle (U j) (U q) (m (slot q))
    rw [dist_symm] at gq
    rw [if_pos rfl] at gj
    simp only [slotTax,otherTime,RatedLine.offset,coord]
    by_cases e : stamp j=stamp q
    · rw [if_pos e,Nat.mul_zero]
      rw [if_pos e.symm] at gq;omega
    rw [if_neg e,Nat.mul_one]
    rw [if_neg (Ne.symm e)] at gq;omega

structure Posting (X d stamp : Dest) (S : Rate) (N M D k b h H J sup cap P : Nat) where
  opens : Dest
  width : Dest
  geometry : Nat → System M k (M*D) b
  sizes : Sizes b h H J sup k
  ok : Fleets X d N M D
  start : opens 0=0
  endT : opens P=N
  step : ∀ t, t<P → opens (t+1)=opens t+J*width t
  phase : ∀ t, t<P → ∀ j, opens t≤j → j<opens t+J*width t → stamp j=t
  supplies : ∀ t, t<P → SupplyGrid (geometry t) (plain X) d N (opens t) J (width t) sup cap

variable {r : Posting X d stamp S N M D k b h H J sup cap P}

theorem Posting.before (r : Posting X d stamp S N M D k b h H J sup cap P)
    (tp : t≤P) : r.opens t≤N := by
  have w : ∀ i, t≤i → i≤P → r.opens t≤r.opens i := by
    intro i
    induction i with
    | zero =>
      intro _ _
      rw [show t=0 by omega];omega
    | succ i ih =>
      intro le endT
      by_cases eq : t=i+1
      · rw [eq];omega
      rw [r.step i endT]
      exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_add_right _ _)
  simpa only [r.endT] using w P tp (Nat.le_refl _)

def Posting.blocks (r : Posting X d stamp S N M D k b h H J sup cap P)
    (price : ∀ j q, j<N → S j q=rateAt a c stamp exc (stamp j) j q) :
    Blocks X d stamp S (recentRate a exc) (extraRate exc) N M k (M*D) b h H J sup cap (maxRate a c) P where
  opens := r.opens
  width := r.width
  geometry := r.geometry
  start := r.start
  endT := r.endT
  step := r.step
  phase := r.phase
  localRate := by
    intro t tp j jl jh q ql qh
    have endT := r.before tp
    rw [r.step t tp] at endT
    rw [price j q (by omega)]
    exact rate_here ((r.phase _ tp q ql qh).trans (r.phase _ tp j jl jh).symm)
  otherRate := by
    intro t tp j _ jh q _
    have endT := r.before tp
    rw [r.step t tp] at endT
    rw [price j q (by omega)]
    exact rate_outside _ _ _ _ _ _ _
  supplies := r.supplies

def Posting.raw (r : Posting X d stamp S N M D k b h H J sup cap P)
    (price : ∀ j q, j<N → S j q=rateAt a c stamp exc (stamp j) j q)
    (finish : Dock n N M D safe X d stamp exc U a c u m)
    (actual : ∀ j, j<N → ∃ w, Dock n N M D safe X d stamp exc U a c (stamp j) w) :
    Raw X d S N (M*D) m U :=
  ⟨recentRate a exc,extraRate exc,maxRate a c,stamp,M,k,b,h,H,J,sup,cap,P,r.sizes,r.blocks price,
    D,fun _ => 3*a,exc,c,r.ok.bands,fun _ hj _ e => finish.cost r.ok hj (actual _ hj) e⟩

#print axioms Posting.raw
end Rated
