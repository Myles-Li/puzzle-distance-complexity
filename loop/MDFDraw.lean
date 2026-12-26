-- SPDX-License-Identifier: MIT
-- 将已证明的原始调用网和每条格点线逐格导出。每行是一张整数表。
import MDFCache
open MDGrid MDVisit MDFlow
namespace MDFlow.Export

def flag (b : Bool) : Nat := if b then 1 else 0
def label (n : Nat) (x : Cell) : Nat := x.2.toNat*n+x.1.toNat

def rowOut (tag : Nat) (xs : List Nat) : IO Unit := IO.println (toString (tag::xs))
def cellsOut (n kind : Nat) (xs : List Cell) := rowOut kind (xs.map (label n))
def fixture (n kind : Nat) (m : Mount) (p : Piece) : IO Unit := do
  let u := m.install p
  rowOut 1 [kind,m.base.1.toNat,m.base.2.toNat,flag m.flipX,flag m.flipY]
  cellsOut n 2 u.ins
  cellsOut n 3 u.outs
  cellsOut n 4 u.core
  rowOut 5 (DirectedTRVB.gather (fun t => [label n t.1,label n t.2]) u.tiles)

def cableOut {X : Type} (n : Nat) : Rope X → IO Unit
  | .done p => cellsOut n 6 p.cells
  | .more p _ t => do
    cellsOut n 6 p.cells
    cableOut n t

def itinerary {A B : Type} [DecidableEq A] [DecidableEq B] (N : Net A B)
    (ρ : A → Bool) (xs : List (Port A B)) : IO Unit := do
  rowOut 7 (flag (ρ N.guard) :: N.taps.seq.map (fun t => flag (ρ t)))
  cellsOut (side N) 8 (xs.map (fun i => nose N (some i) false))

def draw {A B : Type} [DecidableEq A] [DecidableEq B] (N : Net A B) (m r : Nat) : IO Unit := do
  let n := side N
  let xs := (crossings N).seq
  let tbl := entries N xs
  rowOut 0 [m,r,n,N.taps.seq.length,N.clocks.seq.length,(pins N).seq.length,xs.length]
  for t in N.taps.seq do
    let f := MDGrid.mount N (some (.inl t))
    if t=N.guard then fixture n 1 f MDVisit.backup else fixture n 0 f MDVisit.tap
  for c in N.clocks.seq do
    fixture n 2 (MDGrid.mount N (some (.inr c))) MDVisit.clock
  for x in xs do
    fixture n 3 (crossMount N x) MDVisit.cross
  for e in (pins N).seq do
    cableOut n (cable N tbl e)

end MDFlow.Export
