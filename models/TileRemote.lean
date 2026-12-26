-- SPDX-License-Identifier: MIT
-- 任一普通管均含错位数字，且其位置在角格预算球之外。
import TileVia
import HammingMotion
namespace TileNet.Separation
open TileCharge Physical PuzzleLogic
variable {n : Nat} {β : Pos n} {A : Board n} {d : RootPlan}

theorem ordinary_pipe (st : RootStatic d β A) (_pos : 0<d.t) : ∃ j, j∈d.rest := by
  have size := st.total
  simp only [RootPlan.ids,List.length_cons] at size
  cases h : d.rest with
  | nil => rw [h,List.length_nil] at size; omega
  | cons j js => exact ⟨j,by simp⟩

theorem outside (st : RootStatic d β A) (pos : 0<d.t) :
    ∃ x, A x ≠ x ∧ d.allowance+3 ≤ MD (emb β) (emb x) := by
  obtain ⟨j,hj⟩ := ordinary_pipe st pos
  have mem : j∈d.ids := by simp [RootPlan.ids,hj]
  obtain ⟨m,mark,pipe⟩ := st.witness j mem
  obtain ⟨x,loc,label⟩ := (st.square _ mark).1
  have wrong : A x ≠ x := by
    intro eq
    rw [eq,loc] at label
    have dist := m.distances.1
    rw [← label] at dist
    simp [MD] at dist
  refine ⟨x,wrong,?_⟩
  rw [loc,st.home]
  have distinct : Junction.distinct (d.P::d.Q false::d.Q true::d.rest) := st.distinct
  apply Nat.le_of_not_lt
  intro lt
  have atCorner := st.corner _ _ pipe (by omega)
  rcases st.layout _ _ atCorner pipe with ⟨eq,_⟩|⟨i,eq,_⟩
  · exact distinct.1 (by simp [←eq,hj])
  cases i
  · exact distinct.2.1 (by simp [←eq,hj])
  exact distinct.2.2.1 (eq ▸ hj)

theorem rotated_outside (st : RootStatic d β A) (pos : 0<d.t) :
    ∃ x, transform A x≠x ∧ d.allowance+3≤MD (emb (turn β)) (emb x) := by
  obtain ⟨x,diff,far⟩ := outside st pos
  exact ⟨turn x,by simp [diff],by rw [turn_distance]; exact far⟩

#print axioms outside
#print axioms rotated_outside
end TileNet.Separation
