-- 静态几何对接滑步原语。一个时段内可容纳其他时段的全部事件，只有实际执行时段的费率进总账。
import sparse.FrameLane
namespace Rated
open SlideCore SharedGrid RatedLine SharedLine.Spot TimedDrain SlideNet
open SharedLine (Barrier Banded Spot coord)
variable {D n M N i x y z j l a c d0 u t : Nat} {X d stamp exc : Dest} {p : Spot}
    {m : Map} {U : Nat → Cell} {safe : Cell → Prop}

def radius (a c : Nat) (stamp exc : Dest) (u j : Nat) :=
  a + exc j + (if stamp j=u then 0 else c) + 2
def rateAt (a c : Nat) (stamp exc : Dest) (u : Nat) : Rate :=
  fun _ j => 4*radius a c stamp exc u j + 2
def recentRate (a : Nat) (exc : Dest) (j : Nat) := 4*(a+exc j+2)+2
def extraRate (exc : Dest) (j : Nat) := 4*exc j
def maxRate (a c : Nat) := 4*(a+c+2)+2

theorem rate_here (eq : stamp j=u) :
    rateAt a c stamp exc u t j≤recentRate a exc j := by
  simp [rateAt,radius,eq,recentRate]

theorem rate_outside (a c : Nat) (stamp exc : Dest) (u t j : Nat) :
    rateAt a c stamp exc u t j≤maxRate a c+extraRate exc j := by
  unfold rateAt radius maxRate extraRate;split <;> omega

structure Dock (n N M D : Nat) (safe : Cell → Prop) (X d stamp exc : Dest)
    (U : Nat → Cell) (a c u : Nat) (m : Map) : Prop where
  toReach : Reach D M m
  large : 5≤n
  near : 19≤a
  valid : ∀ i, Valid N (M*D) i → inside n (m i)
  pair : ∀ j, j<N → ReservePair n safe (U j) a
  ready : ∀ j, j<N → dist (U j) (m (slot j)) ≤ a+exc j
  dock : ∀ j, j<N → dist (U j) (m (wire (d j))) ≤ a + (if stamp j=u then 0 else c)
  skip : ∀ t i, t<N → X t≤i → i<d t → dist (m (wire (i+1))) (m (wire i)) ≠ 1 →
    Aux n safe (m (wire (i+1))) (m (wire i)) 10

theorem ReservePair.more (e : ReservePair n safe (U j) a) (le : a≤c) :
    ReservePair n safe (U j) c := by
  obtain ⟨u,v,hu,hv,uv,nu,nv,x,y⟩ := e
  exact ⟨u,v,hu,hv,uv,nu,nv,Nat.le_trans x le,Nat.le_trans y le⟩

theorem Dock.op (b : Dock n N M D safe X d stamp exc U a c u m) (z : Fleets X d N M D) :
    Operation n N (M*D) (rateAt a c stamp exc u) safe (plain X) d m := by
  have rad (j) : a≤radius a c stamp exc u j := by unfold radius;omega
  have top := b.near
  refine ⟨z.2.1,?_,b.skip,?_⟩
  · intro t ht
    have h := z.2.1 t ht
    have v := b.valid (wire (d t)) ⟨Nat.lt_of_lt_of_le h.1 h.2.1,h.2.2⟩
    have w := b.valid (slot t) ht
    have hk := b.ready t ht
    have hd := b.dock t ht
    exact pair_aux (cover_aux3 b.large w w v (by have := rad t;omega)
      (by unfold radius;omega) (by unfold radius;omega) (by unfold radius;omega)
      (ReservePair.more (b.pair t ht) (rad t)) (Nat.le_refl _))
  intro t i q ht lo hi qt hit
  have hq := Nat.lt_trans qt ht
  have h := z.2.1 t ht
  have hi0 := Nat.lt_of_lt_of_le h.1 lo
  have hi1 := Nat.le_trans hi h.2.2
  have v := b.valid (wire i) ⟨hi0,Nat.le_of_lt hi1⟩
  have v' := b.valid (wire (i+1)) ⟨by omega,hi1⟩
  have w := b.valid (slot q) hq
  have hk := b.ready q hq
  have hd := b.dock q hq
  rw [hit] at hd
  have e := b.toReach.step z ht lo hi
  have f := triangle (U q) (m (wire i)) (m (wire (i+1)))
  exact cover_aux3 b.large v' v w (by have := rad q;omega)
    (by unfold radius;omega) (by unfold radius;omega) (by unfold radius;omega)
    (ReservePair.more (b.pair q hq) (rad q)) (Nat.le_refl _)

#print axioms Dock.op
end Rated
