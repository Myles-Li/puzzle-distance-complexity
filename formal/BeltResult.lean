-- SPDX-License-Identifier: MIT
import BeltRate
import Reach

/-!
全链条结论。给定合适的盘边长，模式总数任意，允许按盘选取、重叠及按轴收费。
本结论统计真正运行的 A* 和 IDA* 日志。所有短键值、终盘互异和起点可达在内核中证明。
-/
open ClearRows OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Parking
namespace Belt
variable {n : Nat}

theorem hard_family (big : 65536≤n) (mult : 8 ∣ n) :
    let p := n/4096
    let b := n/65536
    (Proper n (goal n p).1 (goal n p).2 ∧ (goal n p).2=((n:Int),(n:Int)) ∧
      ∀ z, InBoard n z → z≠((n:Int),(n:Int)) → ∃ i, (goal n p).1 i=z) ∧
    (∀ w, 2^w ≤ 2*(n*n) → 2^(w*(n*n)) ≤ (countBound n p)^(5*(256*8192))) ∧
    ∃ D, Walk (RealEdge n) (start n) D (goal n p) ∧
      ∀ prune : Bool,
        Searches n p 1 D (jointBound n p b) prune ∧
        (∀ scale, 0<scale → ∀ groups : Puzzle n → List (Group (Tile n)),
          (∀ v, Allocated (groups v) b scale) →
          Searches n p scale D (library n p groups) prune) ∧
        ∀ scale, 0<scale → ∀ H : Puzzle n → Nat,
          Admissible (RealEdge n) H scale (goal n p) →
          FitsBound n p b scale H → Searches n p scale D H prune := by
  let p := n/4096
  have h : Size n p := ⟨big,mult,by omega⟩
  have pc : 0<p := by omega
  have room : 1≤n/65536 ∧ 65536*(n/65536)≤n := by omega
  obtain ⟨D,sol⟩ := reach h
  refine ⟨standard_goal h,fun w e => exponential big e,D,sol,?_⟩
  intro prune
  exact ⟨top h pc room sol prune,
    fun _ pos g ok => patterns h pc room pos g ok sol prune,
    fun _ pos _ adm bound => both_bound h pc room pos bound adm sol prune⟩

#print axioms hard_family
end Belt

