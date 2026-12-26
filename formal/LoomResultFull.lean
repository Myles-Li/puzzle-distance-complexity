-- SPDX-License-Identifier: MIT
import LoomFinish
import LoomResult
/-!
无条件合成。第一条只要几何路径，第二条包含真实搜索和验证过程。
-/
open Belt Belt.Reversed ClearRows Parking OptimalSearch OptimalSearch.Sliding.Hard
namespace Loom.Route
variable {n : Nat}

theorem paths (big : 65536≤n) (mult : 8 ∣ n) :
    ∃ S : Puzzle n, S.2=(3,1) ∧ ∃ out : Fin (count (n/8192)) → Puzzle n,
      (∀ i j, out i=out j → i=j) ∧ Witness n (n/8192) 1 factor S out :=
  family big mult (supply big)

theorem near (large : 2^43≤n) (mult : 8 ∣ n) :
    let r := n/8192
    let N := r^(r*r)
    0<N ∧ 2^(boardBits n)≤N^(2^34) ∧ 2^((bits n)*(n*n))≤N^(2^34) ∧
    (∀ w, 2^w≤2*(n*n) → 2^(w*(n*n))≤N^(2^34)) ∧
    ∃ S : Normal n, S.2=((n:Int)-2,(n:Int)) ∧ Hard n N S ∧ Sharp n N S :=
  complete (by rw [value_discount]; exact large) mult
    (supply (Nat.le_trans (by decide : 65536≤2^43) large))

#print axioms paths
#print axioms near
end Loom.Route
