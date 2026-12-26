-- SPDX-License-Identifier: MIT
-- 一致的下界一旦在起点取等，所有最短路的任意中途盘都取等。
import PayerCutValue
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Cut
variable {n d g m : Nat} {Z : Mask} {S x y : Normal n} {p : Number n}

theorem along (first : Walk (RealEdge n) S g x)
    (last : Walk (RealEdge n) x m (rowGoal n)) (Z : Mask) (p : Number n) :
    sum n Z p S≤g+sum n Z p x := by
  induction first generalizing m with
  | root => rw [Nat.zero_add];exact Nat.le_refl _
  | @snoc g u v _ step ih =>
    have start := ih ((Walk.snoc .root step).join last)
    have high := consistency step last Z p
    omega

def Sharp (n : Nat) (Z : Mask) (p : Number n) (S : Normal n) :=
  sum n Z p S=score n S+2 ∧
  ∀ x g m, Walk (RealEdge n) S g x → Walk (RealEdge n) x m (rowGoal n) →
    g+m=score n S+2 → sum n Z p x=m

theorem sharp (h : Shielded n Z p S)
    (run : Walk (RealEdge n) S (score n S+2) (rowGoal n)) : Sharp n Z p S := by
  have eq := exact_cost h run
  refine ⟨eq,?_⟩
  intro x g m first last amount
  have low := along first last Z p
  have high := sound last Z p
  omega

#print axioms along
#print axioms sharp
end Geo.Cut
