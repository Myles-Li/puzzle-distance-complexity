-- 从小段累计件数和静态线路供给表产生整期账单，单槽额外费中至多 4b 的部分不乘时段数。
import sparse.CrossSwitch
namespace Rated.Mixed
open SlideCore SharedGrid SharedLine.Spot TimedDrain RatedLine
open SharedLine (total total_change total_mono total_const)
variable {k b R s d i j t r u v x y l a c n N P M D h H J sup cap : Nat}
    {X Y stamp exc old : Dest} {m : Map} {U : Nat → Cell} {safe : Cell → Prop} {S : Rate}

structure Posting (X Y stamp : Dest) (N M D k b h H J sup cap P : Nat) where
  tick : Dest
  grid : System M k (M*D) b
  sizes : Cross.Sizes k (M*D) b h H J sup
  kp : 0<k
  ok : Fleets X Y N M D
  asc : Cross.Asc tick
  zero : tick 0=0
  last : tick (P*J)=N
  phase : ∀ t, t<P → ∀ j, tick (t*J)≤j → j<tick ((t+1)*J) → stamp j=t
  supply : Cross.Grid grid X Y tick N J P sup cap

def Posting.raw (r : Posting X Y stamp N M D k b h H J sup cap P)
    (price : ∀ j q, j<N → S j q=rateAt a c stamp exc (stamp j) j q)
    (limit : ∀ j, j<N → exc j ≤ 4*b+old j)
    (finish : Dock n N M D safe X Y stamp exc U a c u m)
    (actual : ∀ j, j<N → ∃ w, Dock n N M D safe X Y stamp exc U a c (stamp j) w) :
    Cross.Raw X Y S N (M*D) m U where
  recent := recentRate a exc
  exc := extraRate old
  cheap := maxRate a c+16*b
  stamp := stamp
  m := M
  k := k
  b := b
  h := h
  H := H
  J := J
  c := sup
  cap := cap
  periods := P
  tick := r.tick
  grid := r.grid
  rows := by
    have last (t) (tp : t<P) : r.tick ((t+1)*J)≤N := by
      exact Nat.le_trans (r.asc _ _ (Nat.mul_le_mul_right _ tp)) (Nat.le_of_eq r.last)
    refine ⟨r.sizes,r.kp,r.asc,r.zero,r.last,r.supply,?_,?_,?_⟩
    · intro t tp j jl jh q ql qh
      exact (r.phase _ tp _ jl jh).trans (r.phase _ tp _ ql qh).symm
    · intro t tp j jl jh q ql qh
      rw [price j q (Nat.lt_of_lt_of_le jh (last t tp))]
      exact rate_here ((r.phase _ tp q ql qh).trans (r.phase _ tp j jl jh).symm)
    intro t tp j jl jh q ql
    have z := Nat.lt_of_lt_of_le jh (last t tp)
    rw [price j q z]
    refine Nat.le_trans (rate_outside _ _ _ _ _ _ _) ?_
    have := limit q (by omega)
    unfold extraRate
    omega
  width := D
  base := fun _ => 3*a
  tax := exc
  across := c
  bands := r.ok.bands
  costs := fun _ hj _ e => finish.cost r.ok hj (actual _ hj) e

#print axioms Posting.raw
end Rated.Mixed

