-- 固定一个参考实格布局。取舍、期号和保护位均由初始票号与目标槽决定。
import sparse.OfferWeights
namespace Ticket
open SlideCore Freight SharedLine Rated
variable {n N i j M k b R s J W : Nat} {p : Cell} {A : Board}

def excess (k b R s J W i : Nat) :=
  spill k b R s (quantity R J W) (slot k R J W i)
def basic (k b R s J W i : Nat) := 2*s+8+excess k b R s J W i
def fixedCost (n k b R s J W : Nat) :=
  quota k R J W*(2*s+8)+Trip.allSpill k b R s (quantity R J W)+2*n*(2*(n*n-quota k R J W))

structure Guide (n k b R s J W : Nat) where
  z : Program n k b R s W J
  table : Table n (quota k R J W)
  cost : ∀ i, i<quota k R J W →
    dist (table.locate i) (front k W J b s (period z.setup.width) i)≤basic k b R s J W i

theorem guide (z : Program n k b R s W J) : Nonempty (Guide n k b R s J W) := by
  let q := z.numbers.mesh
  let f := (period z.setup.width 0).plot q
  obtain ⟨pool⟩ := pool_exists q.pitch q.residues q.size z.numbers.cover z.numbers.room
  obtain ⟨ok,clear⟩ := good_chairs q pool f z.numbers.fit
  let src := fun i => chairMap pool f (slot k R J W i)
  have loc : ExactShift.Good n (quota k R J W) src := by
    exact ⟨fun _ h => ok.valid _ (z.setup.slots.1 _ h),
      fun _ _ h g e => z.setup.slots.2 _ _ h g
        (ok.inj _ _ (z.setup.slots.1 _ h) (z.setup.slots.1 _ g) e)⟩
  let table : Table n (quota k R J W) :=
    ⟨src,loc,fun _ h => clear _ (z.setup.slots.1 _ h)⟩
  refine ⟨z,table,?_⟩
  intro i hi
  have dev := pool.deviation q f (z.setup.slots.1 _ hi)
  have eq : seatRef k b R s (slot k R J W i)=front k W J b s (period z.setup.width) i :=
    (z.setup.data hi).reference b s
  rw [eq,dist_symm] at dev
  exact dev

namespace Guide
variable (g : Guide n k b R s J W)

noncomputable def grant (p : Cell) := g.table.weight (basic k b R s J W) p
noncomputable def setup (A : Board) (i : Nat) :=
  g.grant (square n i)+2*n*g.table.inactive A (square n i)
noncomputable def finish (A : Board) (i : Nat) :=
  g.grant (A (square n i))+2*n*g.table.inactive A (square n i)

theorem grant_limit : Whole n g.grant ≤
    quota k R J W*(2*s+8)+Trip.allSpill k b R s (quantity R J W) := by
  unfold grant
  rw [g.table.totalWeight]
  unfold basic
  rw [total_add,total_const]
  exact Nat.add_le_add (Nat.le_refl _) (spill_charge g.z.setup.slots b s)

theorem setup_bound (board : IsBoard n A) :
    total (n*n) (g.setup A) ≤ fixedCost n k b R s J W := by
  unfold setup
  rw [total_add,total_mul]
  exact Nat.add_le_add g.grant_limit (Nat.mul_le_mul_left _ (g.table.inactive_sum board))

theorem finish_bound (board : IsBoard n A) :
    total (n*n) (g.finish A) ≤ fixedCost n k b R s J W := by
  unfold finish
  rw [total_add,total_mul]
  exact Nat.add_le_add (Nat.le_trans (map_whole board _) g.grant_limit)
    (Nat.mul_le_mul_left _ (g.table.inactive_sum board))

theorem grant_pays (h : g.table.find p<quota k R J W) :
    dist p (front k W J b s (period g.z.setup.width) (g.table.find p))≤g.grant p := by
  have cost := g.cost _ h
  rw [g.table.inverse h] at cost
  rw [grant,Table.weight,if_pos h]
  exact cost

#print axioms setup_bound
#print axioms finish_bound
end Guide
end Ticket
