/-
SPDX-License-Identifier: MIT
标准滑块搜索末端。Network 是由盘面几何给出的两段真实流。
目标物理格是普通行序盘，空格在右下角。整数尺度 L 可以任意大。
-/
import GeoRate
import GeoProgram
open Parking OptimalSearch Belt.Reversed
namespace Geo
set_option maxHeartbeats 1000000
variable {n q : Nat}

-- 仅依赖一般规模的实际路径构造。无整除要求。
theorem complete (big : 512≤n) (net : Network n (n/256)) :
    let q := n/256
    let N := Belt.fact q ^ q
    0<N ∧ 2^(inputBits n)≤N^6193152 ∧
    (∀ w, 2^w≤2*(n*n) → 2^(w*(n*n))≤N^6193152) ∧
    ∃ S : Normal n, Hard n N S := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  have near : n≤384*(n/256) := by omega
  exact ⟨positive _,bit_growth big,fun _ h => growth two near h,program two fit net⟩

-- 完全展开的程序量词，便于在附录中直接引用。
theorem actual (two : 2≤q) (fit : 256*q≤n) (net : Network n q) :
    ∃ S : Normal n, Cloud n (Belt.fact q ^ q) S ∧
    ∀ L, 0<L → ∀ H : Normal n → Nat,
      Admissible (RealEdge n) H L (rowGoal n) →
      (∀ x g h, Walk (RealEdge n) S g x → Walk (RealEdge n) x h (rowGoal n) →
        g+h=score n S → 0<h → H x<L*h) →
      ∀ next, Enumerates (RealEdge n) next → ∀ prune,
        EveryRun (RealEdge n) next H L S (rowGoal n) prune (Belt.fact q ^ q) ∧
        ∀ d, Exact (RealEdge n) S (rowGoal n) d →
          VerifyRuns next H L S (rowGoal n) d prune (Belt.fact q ^ q) := by
  obtain ⟨S,hard⟩ := program two fit net
  exact ⟨S,hard.1,fun L pos H => hard.2.1 L H pos⟩

-- 同一初盘对任意正尺度均可取最强严格低估。非目标误差恰为 1/L。
theorem arbitrary_precision (two : 2≤q) (fit : 256*q≤n) (net : Network n q) :
    ∃ S : Normal n, Cloud n (Belt.fact q ^ q) S ∧
      ∀ L, 0<L → Examples n (Belt.fact q ^ q) S L := by
  obtain ⟨S,hard⟩ := program two fit net
  exact ⟨S,hard.1,hard.2.2.2⟩

#print axioms complete
#print axioms actual
#print axioms arbitrary_precision
end Geo
