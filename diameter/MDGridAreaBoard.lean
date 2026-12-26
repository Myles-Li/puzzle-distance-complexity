-- SPDX-License-Identifier: MIT
-- 同一二次界直接施于实际印出的盘面及其全体标签。
import MDAreaRatio
import MDRawGrid
import MDCallPrice
namespace MDGrid
open MDScene MDFlow.Input MDCalls MDJoin
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

theorem area_ratio :
    let n := (layout N).n
    let M := Geo.score n (board n (printing N))
    25*M ≤ n*n ∧ n*n ≤ 68*M := by
  dsimp only
  rw [printing_score]
  exact predicted_area N

theorem input_ratio (cs : Raw) :
    let n := (layout (net cs)).n
    let M := Geo.score n (board n (printing (net cs)))
    28*M ≤ n*n ∧ n*n ≤ 56*M := by
  dsimp only
  rw [printing_score]
  obtain ⟨u,v,_⟩ := exact_size cs
  unfold taps at u
  unfold clocks at v
  exact predicted_ratio _ (by omega) (by omega)

end MDGrid
#print axioms MDGrid.area_ratio
#print axioms MDGrid.input_ratio
