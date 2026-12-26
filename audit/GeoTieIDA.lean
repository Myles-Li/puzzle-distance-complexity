-- SPDX-License-Identifier: MIT
-- 同一几何标记族上的精确 IDA*。最终成功轮也只展开 D 个不同状态。
import GeoTieStop
import TieIDA
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo
open OptimalSearch.AStar.Tie
variable {n N q scale : Nat} {S u : Normal n}

def IDADirect (n scale : Nat) (S : Normal n) : Prop :=
  let D := score n S
  ∀ prune fuel, ∃ r,
    IDAStar.run (adjacent n) (exactScore n scale) scale S (rowGoal n)
      prune (fuel+1)=some r ∧
    r.last=none ∧ r.threshold=scale*D ∧ r.goal.x=rowGoal n ∧ r.goal.g=D ∧
    IDAStar.Perfect.Route (RealEdge n) (IDAStar.root S) r.finalLog r.goal ∧
    r.finalLog.length=D ∧ cardinal (r.finalLog.map IDAStar.Frame.x)=D

theorem Cloud.ida_exact (data : Cloud n N S) (pos : 0<scale) :
    IDADirect n scale S :=
  IDAStar.Perfect.direct (standard_edges n) data.returns data.2.1 pos

theorem cloud_exact (two : 2≤q) (fit : 256*q≤n) (net : Network n q) :
    ∃ S, Cloud n (multiplicity q) S ∧
      ∀ L, 0<L → Contrast n (multiplicity q) L S ∧ Stops n L S (exactScore n L) ∧
        IDADirect n L S := by
  obtain ⟨S,data⟩ := cloud two fit net
  exact ⟨S,data,fun _ pos => ⟨data.tie (positive q) pos,
    data.stop_exact (positive q) pos,data.ida_exact pos⟩⟩

end Geo
#print axioms Geo.Cloud.ida_exact
#print axioms Geo.cloud_exact
