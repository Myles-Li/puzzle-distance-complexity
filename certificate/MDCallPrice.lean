-- SPDX-License-Identifier: MIT
-- 从真实有限盘按标签计算的曼哈顿和，与几何布线的闭式费用完全相等。
import MDCallMass
import MDTrackTotal
import MDRealStart
namespace MDCalls
open MDScene MDFlow MDVisit MDJoin MDGrid
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def formula : Nat :=
  17*blocks N + 343*N.taps.seq.length + 164*N.clocks.seq.length + 78 +
    8*(crossings N).seq.length

theorem printing_price : amount (printing N)=formula N := by
  rw [printing_amount,track_total,formula]
  omega

theorem printing_score : Geo.score (layout N).n (board (layout N).n (printing N))=
    17*blocks N + 343*N.taps.seq.length + 164*N.clocks.seq.length + 78 +
      8*(crossings N).seq.length :=
  (printed N).score.trans (printing_price N)

#print axioms printing_price
#print axioms printing_score
end MDCalls
