-- SPDX-License-Identifier: MIT
import TinyExact
import TinyCensus

/-!
五阶实例的最终计数。两种展开下界的触发条件由 Forced 中的搜索定义给出。
方向串的数目精确计数严格前缀树，盘面的数目精确计数去重后的严格区域。
-/
open Parking OptimalSearch Belt.Reversed
namespace Geo.Tiny.Sample

theorem exact_counts :
    Count 45584 (fun x => ∃ g, Strict (RealEdge 5) (score 5) 1 65 S g x) ∧
    Count 99980 (fun w => ∃ y, Below w y) :=
  census ok_whole ok_flags first all_paths

theorem summary :
    Belt.Solid 5 S ∧ Follows S answer.toList (rowGoal 5) ∧ answer.toList.length=65 ∧
    Exact (RealEdge 5) S (rowGoal 5) 65 ∧ score 5 S=63 ∧
    Forced 5 45584 1 65 S (score 5) ∧
    Count 45584 (fun x => ∃ g, Strict (RealEdge 5) (score 5) 1 65 S g x) ∧
    Count 99980 (fun w => ∃ y, Below w y) :=
  ⟨play.1,play.2,length_answer,optimal,cost,forced,exact_counts⟩

#print axioms summary
end Geo.Tiny.Sample
