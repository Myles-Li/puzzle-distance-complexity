-- SPDX-License-Identifier: MIT
-- 每个交叉新加两格，也多切出两条线。二者在外线曼哈顿费用中恰好相消。
import MDSegmentCost
namespace MDGrid
open MDScene DirectedTRVB OptimalSearch
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

theorem track_total (e : Enum (Wide T C (Crossing N))) :
    total (e.seq.map (fun i => ((layout N).mid i).length + 1)) =
    17*blocks N + 335*N.taps.seq.length + 160*N.clocks.seq.length + 76 := by
  have u := mass.balance (line_balance N) (pins N).seq
  rw [mass.add,mass.const,Nat.one_mul,equal_charge,equal_charge,mass.add,
    mass.muli,ends_cost,pins_len] at u
  have k := mass.eq (edgeCost N) e (departures N)
  change mass _ _ = mass _ (gather (origins N) (pins N).seq) at k
  rw [mass.collect] at k
  change mass (edgeCost N) e.seq=_
  change _ = 17*mass (fun x => blockCost N x) (pins N).seq + _ + _ + _
  omega

theorem segment_count (e : Enum (Wide T C (Crossing N))) :
    e.seq.length = (pins N).seq.length + 2*(crossings N).seq.length := by
  have h := mass.eq (fun _ => 1) e (departures N)
  rw [mass.const,mass.const,Nat.one_mul,Nat.one_mul,departures_count] at h
  exact h

theorem cell_total (e : Enum (Wide T C (Crossing N))) :
    total (e.seq.map (fun i => ((layout N).track i).length)) =
    17*blocks N + 338*N.taps.seq.length + 162*N.clocks.seq.length + 77 +
      2*(crossings N).seq.length := by
  have k (i : WidePin N) : ((layout N).track i).length = edgeCost N i + 1 := by
    simp [Layout.track,edgeCost]
  have u : mass (edgeCost N) e.seq =
      17*blocks N + 335*N.taps.seq.length + 160*N.clocks.seq.length + 76 :=
    track_total N e
  change mass (fun i => ((layout N).track i).length) e.seq=_
  rw [mass.same k,mass.add,u,mass.const,Nat.one_mul,segment_count,pins_len]
  omega

end MDGrid
#print axioms MDGrid.track_total
#print axioms MDGrid.segment_count
#print axioms MDGrid.cell_total
