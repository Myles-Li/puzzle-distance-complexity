-- SPDX-License-Identifier: MIT
-- 提供一条已知最优解及实际棋盘表。将 bias 从 1 改为 0，外框和尺寸不变。
import TileEqual
namespace TileNet.Frame.Site
open AIG DirectedTRVB PuzzleLogic Physical TileCharge
variable {I G : Type} [DecidableEq I] [DecidableEq G] {d : Circuit I G}
    {ii : Enum (Option I)} {gg : Enum (Option G)}
    (g : AIG.Frame.Blueprint (Guard.circuit d) ii gg none) (l : Layers d)

def freeBoard : Board (width g 0) :=
  start g (m:=0) Fin.elim0 (fun {i} => Fin.elim0 i) Fin.elim0 (Nat.zero_le 1)

def freeWalk : List (Pos (width g 0)) :=
  route g (m:=0) Fin.elim0 (fun {i} => Fin.elim0 i) Fin.elim0 (Nat.zero_le 1)
    (Guard.layers l) (Guard.extend true (fun _ => false))

def even : Instance :=
  ⟨width g 0,turn (home g 0),transform (freeBoard g),(freeWalk g l).map turn⟩

theorem free_ok :
    Tie.Raw (home g 0) (freeBoard g) (freeWalk g l) (∃ x, eval l x=true) := by
  letI := g.q.eq
  let pick : Fin 0 → Option I := Fin.elim0
  have one : Marked.Injective pick := fun {i} => Fin.elim0 i
  let h := verified g pick one Fin.elim0 (Nat.zero_le 1)
  have loc := at_corner g 0
  have low := side_pos (blue g).2.1
  have cap : h.kit.plan.limit≤2*(width g 0*width g 0) := (h.length_limit low).2
  obtain ⟨ok,sz,_,away⟩ := route_ok g pick one Fin.elim0 (Nat.zero_le 1) (Guard.layers l)
    _ (Guard.easy l (fun _ => false))
  exact h.tie_raw l loc cap ok sz away

theorem even_ok :
    let r := (even g l).save.restore
    Tie.Primary r.blank r.board r.path (∃ x, eval l x=true) := by
  rw [Instance.reload]
  dsimp only [even]
  exact (free_ok g l).flip

#print axioms free_ok
#print axioms even_ok
end TileNet.Frame.Site

namespace TileNet.Formula
open TileNet.Frame PuzzleLogic Physical
variable {I : Type} [DecidableEq I] (q : Form I)

def equalPuzzle : Record := (Site.even (draw q) (chip q).schedule).save

theorem equal_correct :
    let r := (equalPuzzle q).restore
    Tie.Primary r.blank r.board r.path (∃ x, sat q x) := by
  have h := Site.even_ok (draw q) (chip q).schedule
  rw [propext (accepts q)] at h
  exact h

theorem output_size {r : Instance} {H : Prop}
    (h : Tie.Primary r.save.restore.blank r.save.restore.board r.save.restore.path H) :
    r.save.cells.length=r.save.n*r.save.n ∧ r.save.pairs≤1+4*(r.save.n*r.save.n) := by
  rw [Instance.reload] at h
  have len : r.save.cells.length=r.n*r.n := by
    simp only [Instance.save,Record.expand,List.length_map,positions]
  have size := h.length.2
  refine ⟨len,?_⟩
  change 1+2*r.save.cells.length+r.path.length≤1+4*(r.n*r.n)
  omega

theorem equal_size :
    let r := equalPuzzle q
    r.n=(puzzle q).n ∧ r.n≤fourth q.size ∧ r.cells.length=r.n*r.n ∧
      r.pairs≤1+4*(r.n*r.n) := by
  have size := output_size (r:=Site.even (draw q) (chip q).schedule) (Site.even_ok _ _)
  have same : (equalPuzzle q).n=(puzzle q).n := by
    change Site.width (draw q) 0=Site.width (draw q) 0
    rfl
  exact ⟨same,Nat.le_trans (Nat.le_of_eq same) (certified q).1,size⟩

#print axioms equalPuzzle
#print axioms equal_correct
#print axioms equal_size
end TileNet.Formula


