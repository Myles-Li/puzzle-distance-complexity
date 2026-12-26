-- SPDX-License-Identifier: MIT
-- 单一语法入口。只输入有限布尔公式，输出标准盘完整表与具体给定解；所有布局、端口和材料均内生。
import TileReduction
import RibbonBlueprint
namespace TileNet.Formula
open PuzzleLogic DirectedTRVB AIG TileNet.Frame
variable {I : Type} [DecidableEq I] (q : Form I)

def draw : Layout q :=
  AIG.Frame.blueprint (Guard.circuit (chip q).net) (rows q) (columns q) none

theorem counts : Site.Budget (draw q) := by
  obtain ⟨ties,cols⟩ := AIG.Frame.exact_plan (Guard.circuit (chip q).net) (rows q) (columns q) none
  exact Site.by_counts _ ties cols

def puzzle : Record := render q (draw q)

theorem certified : (puzzle q).n≤fourth q.size ∧ Output q (puzzle q) :=
  compact_size q (draw q) (counts q)

theorem result :
    let r := (puzzle q).restore
    (Within (ordinary r.blank) r.board (r.path.length-2) ↔ ∃ x, sat q x) ∧
    (Exact (ordinary r.blank) r.board (r.path.length-2) ↔ ∃ x, sat q x) ∧
    (Optimal (ordinary r.blank) r.board r.path ↔ ¬ ∃ x, sat q x) :=
  decision q (draw q)

theorem guarantee :
    let r := (puzzle q).restore
    Witness r.blank r.board r.path (∃ x, sat q x) ∧
      ∀ i, TileCharge.MD (Physical.emb (r.board i)) (Physical.emb i)≤2 :=
  (certified q).2.1

#print axioms counts
#print axioms puzzle
#print axioms certified
#print axioms result
#print axioms guarantee
end TileNet.Formula
