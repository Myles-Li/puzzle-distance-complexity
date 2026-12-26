-- SPDX-License-Identifier: MIT
-- 从实表按直达段中间格求移动费用，再与真实方盘的逐牌之和对齐。
import MDGridPreview
import MDGridAreaBoard
namespace MDGrid.Tables
open MDScene MDFlow.Input MDCalls MDJoin OptimalSearch
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def fee := total ((build N).val.legs.map (fun p => p.2.2.2.1.length+1))
def volume := total ((build N).val.legs.map (fun p => p.2.2.2.1.length+2))

theorem fee_eq : fee N =
    17*blocks N + 335*N.taps.seq.length + 160*N.clocks.seq.length + 76 := by
  rw [fee,generated,spec,List.map_map]
  exact track_total N (departures N)

theorem volume_eq : volume N =
    17*blocks N + 338*N.taps.seq.length + 162*N.clocks.seq.length + 77 +
    2*(crossings N).seq.length := by
  rw [volume,generated,spec,List.map_map]
  have v := cell_total N (departures N)
  simp only [Layout.track,List.length_cons,List.length_append,List.length_nil] at v
  exact v

theorem measured :
    fee N + 8*N.taps.seq.length + 4*N.clocks.seq.length+8*(build N).val.xs.length + 2 =
    Geo.score (layout N).n (board (layout N).n (printing N)) := by
  rw [printing_score,fee_eq,generated]
  simp only [spec]; omega

theorem report_score (cs : Raw) :
    let N := net cs
    (report cs).2.2.2.2.2.1=Geo.score (layout N).n (board (layout N).n (printing N)) :=
  measured (net cs)

theorem active_fraction :
    volume N ≤ predicted N ∧ 7*predicted N ≤ 8*volume N := by
  have t := (block_order N).1
  have s := cross_count N
  rw [volume_eq,predicted]
  omega

theorem active_output (cs : Raw) :
    let N := net cs
    let n := (layout N).n
    28*volume N ≤ n*n ∧ n*n ≤ 64*volume N := by
  have h := input_ratio cs
  dsimp only at h ⊢
  rw [printing_score] at h
  have t := active_fraction (net cs)
  unfold predicted at t
  omega

end MDGrid.Tables
#print axioms MDGrid.Tables.report_score
#print axioms MDGrid.Tables.active_output
