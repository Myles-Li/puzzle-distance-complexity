-- SPDX-License-Identifier: MIT
-- 主定理。公式输出上的等长平台分裂、连续边替换临界值和状态邻域阻断。
import TileSharp
namespace TileNet.Formula
open Physical TileCharge PuzzleLogic Separation Plateau TileNet.Frame
variable {I : Type} [DecidableEq I] (q : Form I)

theorem many_steps :
    let r := (puzzle q).restore
    3≤r.n ∧ 6≤r.path.length := by
  have qpos : 1≤q.size := by
    cases q <;> simp [Form.size]
  have min := gigantic q
  have sq := Nat.mul_le_mul qpos qpos
  have big : 4≤(puzzle q).restore.n := by change 4≤(puzzle q).n; omega
  obtain ⟨_,_,d,_,_,far,_,length,_⟩ := linear_isolation q
  have cost := length _ (guarantee q).1.solution
  have large := far.1
  omega

theorem exact_edit_radius (k : Nat) :
    let r := (puzzle q).restore
    Improve r.blank r.board r.path k ↔ (∃ x, sat q x) ∧ r.path.length≤k+1 :=
  (band_cut q).sharp (many_steps q).2 k

theorem neighborhood_barrier :
    let r := (puzzle q).restore
    ∃ D, Large q.size r.n D ∧
      ∀ u, Plateau.Reach r.path (Band r.blank r.board r.path.length) (Near r.blank r.board D) u →
        u.length=r.path.length := by
  obtain ⟨z,wrong,large⟩ := corner_distance q
  have room := (many_steps q).1
  have low := large.1
  refine ⟨_,large,?_⟩
  intro u h
  exact (band_cut q).neighborhood wrong (by unfold radius; omega) h

theorem plateau :
    let r := (puzzle q).restore
    r.Valid (∃ x, sat q x) ∧
    (∀ k, Improve r.blank r.board r.path k ↔ (∃ x, sat q x) ∧ r.path.length≤k+1) ∧
    ∃ D, Large q.size r.n D ∧
      ∀ u, Plateau.Reach r.path (Band r.blank r.board r.path.length) (Near r.blank r.board D) u →
        u.length=r.path.length :=
  ⟨guarantee q,exact_edit_radius q,neighborhood_barrier q⟩

#print axioms many_steps
#print axioms exact_edit_radius
#print axioms neighborhood_barrier
#print axioms plateau
end TileNet.Formula


