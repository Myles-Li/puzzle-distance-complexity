-- 按物理普通槽的顺序建一张查询表。两端只需相同的查询表，票号顺序可以不同。
import sparse.CrossHits
import sparse.OfferWeights
import sparse.CrossAssign
namespace Ticket.Fold
open SlideCore Freight SharedLine Rated
variable {n N i j M k b R s J Q D : Nat} {p : Cell} {A : Board}

def basic (k b R s Q i : Nat) := 2*s+8+Rated.Mixed.Trip.damage k b R s (quantity R Q) i
def fixedCost (n k b R s Q : Nat) :=
  quota k R Q*(2*s+8)+Rated.Mixed.Trip.allSpill k b R s (quantity R Q)+2*n*(2*(n*n-quota k R Q))

structure Guide (n k b R s Q J D : Nat) where
  z : Program n k b R s Q J
  sq : D*D=R
  table : Table n (quota k R Q)
  cost : ∀ i, i<quota k R Q →
    dist (table.locate i) (Rated.Mixed.flatRef k b R s i)≤basic k b R s Q i

theorem guide (z : Program n k b R s Q J) (sq : D*D=R) : Nonempty (Guide n k b R s Q J D) := by
  let q := z.numbers.mesh
  let f := (pins z.setup.width 0).plot q
  obtain ⟨pool⟩ := pool_exists q.pitch q.residues q.size z.numbers.cover z.numbers.room
  obtain ⟨ok,clear⟩ := good_chairs q pool f z.numbers.fit
  let table : Table n (quota k R Q) := ⟨chairMap pool f,ok,clear⟩
  refine ⟨z,sq,table,?_⟩
  intro i hi
  rw [dist_symm]
  exact Rated.Mixed.flat_chair pool q f hi

namespace Guide
variable (g : Guide n k b R s Q J D)

noncomputable def grant (p : Cell) := g.table.weight (basic k b R s Q) p
noncomputable def setup (A : Board) (i : Nat) :=
  g.grant (square n i)+2*n*g.table.inactive A (square n i)
noncomputable def finish (A : Board) (i : Nat) :=
  g.grant (A (square n i))+2*n*g.table.inactive A (square n i)

theorem grant_limit : Whole n g.grant ≤
    quota k R Q*(2*s+8)+Rated.Mixed.Trip.allSpill k b R s (quantity R Q) := by
  unfold grant
  rw [g.table.totalWeight]
  unfold basic
  rw [total_add,total_const]
  have full : Assignment (seats k R (quantity R Q)) id :=
    ⟨fun _ e => e,fun _ _ _ _ e => e⟩
  exact Nat.add_le_add (Nat.le_refl _) (Rated.Mixed.Trip.full_cost full b s)

theorem setup_bound (board : IsBoard n A) :
    total (n*n) (g.setup A) ≤ fixedCost n k b R s Q := by
  unfold setup
  rw [total_add,total_mul]
  exact Nat.add_le_add g.grant_limit (Nat.mul_le_mul_left _ (g.table.inactive_sum board))

theorem finish_bound (board : IsBoard n A) :
    total (n*n) (g.finish A) ≤ fixedCost n k b R s Q := by
  unfold finish
  rw [total_add,total_mul]
  exact Nat.add_le_add (Nat.le_trans (map_whole board _) g.grant_limit)
    (Nat.mul_le_mul_left _ (g.table.inactive_sum board))

theorem grant_pays (h : g.table.find p<quota k R Q) :
    dist p (Rated.Mixed.flatRef k b R s (g.table.find p))≤g.grant p := by
  have cost := g.cost _ h
  rw [g.table.inverse h] at cost
  rw [grant,Table.weight,if_pos h]
  exact cost

#print axioms setup_bound
#print axioms finish_bound
end Guide
end Ticket.Fold


