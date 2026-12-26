-- SPDX-License-Identifier: MIT
-- 有限公式入口。尺寸只取决于语法树节点数。输出表系逐格生成，给定解是具体坐标列表。
import TileFormula
namespace TileNet.Formula
open PuzzleLogic DirectedTRVB AIG TileNet.Frame
variable {I : Type} [DecidableEq I] (q : Form I)

def lengthBound (k : Nat) := 66+159*k
def frameBound (k : Nat) := 500+100*lengthBound k+200*(lengthBound k*lengthBound k)
def vertexBound (k : Nat) := 52+8*(k+2)+98*(4*k+1)+10*(lengthBound k*lengthBound k)
def sixth (k : Nat) :=
  let L := frameBound k
  4000000*((4*(L*L)+2)*(2*L+1))
def fourth (k : Nat) := 16000000*(vertexBound k*(2*frameBound k+1))

theorem frame_size : Site.outerBound (rows q) (columns q)≤frameBound q.size := by
  have p : ports (rows q) (columns q)≤lengthBound q.size := terminals q
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ p) _)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul p p))

theorem vertex_size : wireBound (rows q) (columns q)≤vertexBound q.size := by
  have p : ports (rows q) (columns q)≤lengthBound q.size := terminals q
  have ri : (rows q).seq.length≤q.size+2 := by
    simp only [rows,FormulaCompile.option,List.length_cons,List.length_map]
    exact inputs q
  have ci : (columns q).seq.length≤4*q.size+1 := by
    simp only [columns,FormulaCompile.option,List.length_cons,List.length_map]
    exact Nat.add_le_add_right (gates q) 1
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ ri) _) (Nat.mul_le_mul_left _ ci))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul p p))

theorem sixth_size : Site.polynomial (rows q) (columns q) 0≤sixth q.size := by
  have e := frame_size q
  simp only [Site.polynomial,sixth,Nat.zero_add,Nat.one_mul]
  exact Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul e e)) _)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ e) _))

theorem fourth_size : Site.quartic (rows q) (columns q) 0≤fourth q.size := by
  simp only [Site.quartic,fourth,Nat.zero_add,Nat.one_mul]
  exact Nat.mul_le_mul_left _
    (Nat.mul_le_mul (vertex_size q) (Nat.add_le_add_right (Nat.mul_le_mul_left _ (frame_size q)) _))

variable (b : Layout q)
def render : Record := Site.deliver b (chip q).schedule

def Output (r : Record) :=
  r.restore.Valid (∃ x, sat q x) ∧ r.cells.length=r.n*r.n ∧
    r.pairs≤1+4*(r.n*r.n) ∧ r.replay.1=true ∧ r.replay.2≤Record.limit r.n

theorem sound : Output q (render q b) := by
  have res := (Site.delivered b (chip q).schedule).2
  rw [propext (accepts q)] at res
  exact res

theorem regular : (render q b).n≤sixth q.size ∧ Output q (render q b) :=
  ⟨Nat.le_trans (Site.delivered b (chip q).schedule).1 (sixth_size q),sound q b⟩

theorem compact_size (cost : Site.Budget b) :
    (render q b).n≤fourth q.size ∧ Output q (render q b) :=
  ⟨Nat.le_trans (Site.compact b cost 0) (fourth_size q),sound q b⟩

theorem decision :
    let r := (render q b).restore
    (Within (ordinary r.blank) r.board (r.path.length-2) ↔ ∃ x, sat q x) ∧
    (Exact (ordinary r.blank) r.board (r.path.length-2) ↔ ∃ x, sat q x) ∧
    (Optimal (ordinary r.blank) r.board r.path ↔ ¬ ∃ x, sat q x) :=
  let w := (sound q b).1.1
  ⟨w.within,w.exact,w.best⟩

#print axioms regular
#print axioms compact_size
#print axioms decision
end TileNet.Formula
