-- SPDX-License-Identifier: MIT
-- 棋盘输出的计费版。原料为制作完成的方块表，每格从表首依次查找第一个覆盖它的方块。
import TileCheck
namespace TileNet.Paint
open TileCharge Physical PuzzleLogic TileNet.Frame
variable {n : Nat}

def search (x : Cell) : List Mark → Option Mark × Nat
  | [] => (none,1)
  | m::ms => if x∈m.labels then (some m,1) else
    let r := search x ms
    (r.1,r.2+1)

theorem search_ok (x : Cell) (ms : List Mark) :
    (search x ms).1=Grid.lookup x ms ∧ (search x ms).2≤ms.length+1 := by
  induction ms with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons m ms ih =>
    simp only [search,Grid.lookup,List.length_cons]
    split
    · exact ⟨rfl,by omega⟩
    exact ⟨ih.1,by omega⟩

def label (x : Cell) : Option Mark → Cell
  | none => x
  | some m => Grid.letter m x

def printRows (ms : List Mark) (β : Pos n) : List (Pos n) → Replay.Cells n × Nat
  | [] => ([],0)
  | p::ps =>
    let x := emb (turn p)
    let t := search x ms
    let r := printRows ms β ps
    ((p,turn (Upper.index β (label x t.1)))::r.1,t.2+1+r.2)

theorem rows_ok (ms : List Mark) (β : Pos n) (ps : List (Pos n)) :
    (printRows ms β ps).1=Record.expand (transform (Grid.board β ms)) ps ∧
      (printRows ms β ps).2≤ps.length*(ms.length+2) := by
  induction ps with
  | nil => exact ⟨rfl,by simp [printRows]⟩
  | cons p ps ih =>
    obtain ⟨e,c⟩ := search_ok (emb (turn p)) ms
    simp only [printRows,e,ih.1,List.length_cons,Nat.succ_mul]
    refine ⟨?_,by omega⟩
    have same (x : Cell) : label x (Grid.lookup x ms) = Grid.readCell ms x := by
      rw [Grid.readCell]
      cases Grid.lookup x ms <;> rfl
    rw [same]
    rfl

def emit (ms : List Mark) (β : Pos n) := printRows ms β (locations n)

theorem cost {d : RootPlan} {β : Pos n} {A : Board n} (h : RootStatic d β A) :
    4*(emit d.marks β).2≤n*n*(n*n+8) := by
  have e := (rows_ok d.marks β (locations n)).2
  rw [positions] at e
  have bound := Nat.mul_le_mul_left 4 e
  rw [Nat.mul_left_comm] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_left _ (by have m := capacity h; omega))

#print axioms rows_ok
#print axioms cost
end TileNet.Paint

