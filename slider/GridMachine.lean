-- SPDX-License-Identifier: MIT
import GridFamily
import Commission

/-!
从一个零件工厂同时得到所有输入的双端装配证书。
证明中不需要假设每棵树对应某条走法。
-/
namespace Grid
open TileCharge Physical SwitchCost Upper.Forge
variable {m n : Nat} {k : Kit} {w : Wires m} {z y : Bits m}
  {i : Bool} {vs : List Nat} {β : Pos n}

namespace Family

theorem build (spec : Spec k n) (slots : Marked k (w.tags z)) :
    Nonempty (Family w k n) := by
  obtain ⟨a⟩ := factory_available spec
  exact ⟨⟨spec,z,slots,a⟩⟩

variable (a : Family w k n)

def machine (z : Bits m) (i : Bool) (vs : List Nat) := (a.forInput z).machine i vs

theorem base_remain (z : Bits m) (i : Bool) :
    (w.retarget k z).plan.remaining i = k.plan.remaining i := by
  rw [unfolded,unfolded]
  rfl

theorem assembled (names : Named k) (alt : Alternating k) (z : Bits m)
    (tree : Junction.Tree k.g (k.plan.remaining i) vs) :
    Assembly (a.kit z) i vs (a.machine z i vs) := by
  have actual : Junction.Tree (w.retarget k z).g ((w.retarget k z).plan.remaining i) vs := by
    rw [base_remain]
    exact tree
  exact (a.forInput z).assembled (reset_spec _ a.spec) (named z names)
    (alternating z alt) actual

theorem static_route (names : Named k) (alt : Alternating k) (z : Bits m)
    (tree : Junction.Tree k.g (k.plan.remaining i) vs) :
    (a.machine z i vs).Static (a.root z) i vs n :=
  a.dual z tree (a.assembled names alt z tree)

end Family

namespace Family
variable (a : Family w k n)

theorem solve (names : Named k) (alt : Alternating k) (home : emb β = corner0) (z : Bits m)
    (tree : Junction.Tree k.g (k.plan.remaining i) vs) :
    ∃ qs, Walk β (a.input β z) β qs id β ∧ qs.length = (a.root z).cost i vs ∧
      BothEnds β qs i := by
  apply Upper.Network.Dual.exact_route (a.static home z) (a.cover z) _ (a.static_route names alt z tree)
  change Junction.Tree (a.kit z).g ((a.kit z).plan.remaining i) vs
  rw [a.graph,a.remaining]
  exact tree

#print axioms build
#print axioms static_route
#print axioms solve

end Family

end Grid
