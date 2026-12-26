-- SPDX-License-Identifier: MIT
import Init
/-!
曼哈顿局部单元的公共表示。坐标从零起，先横后纵。
牌表用当前位置与目标位置，步字用空格起点与终点。保底运行允许临时增加距离，
但要核验整段总长度仅多两步。
-/
namespace MDVisit

abbrev Cell := Int × Int
abbrev Stock := List (Cell × Cell)
abbrev Word := List (Cell × Cell)

structure Piece where
  core : List Cell
  tiles : Stock
  ins : List Cell
  outs : List Cell
  deriving DecidableEq, Repr

def md (x y : Cell) := (x.1-y.1).natAbs+(x.2-y.2).natAbs

def amount : Stock → Nat
  | [] => 0
  | (x,z)::s => md x z + amount s

def move (s : Stock) (x y : Cell) : Stock :=
  s.map (fun t => if t.1=y then (x,t.2) else t)

def Vacant (s : Stock) (x : Cell) := ∀ z, (x,z)∉s
def Settled (s : Stock) := ∀ x z, (x,z)∈s → x=z

def Step (loose : Bool) (s : Stock) (x y : Cell) :=
  md x y=1 ∧ Vacant s x ∧ ∃ z, (y,z)∈s ∧ (loose=true ∨ md x z+1=md y z)

inductive Play (loose : Bool) : Stock → Word → Stock → Prop
  | nil {s} : Play loose s [] s
  | cons {s t x y w} (act : Step loose s x y) (tail : Play loose (move s x y) w t) :
      Play loose s ((x,y)::w) t

def Begin (p : Piece) (q : Option Cell) (x : Cell) :=
  match q with
  | none => x∈p.ins
  | some a => x=a

def after (p : Piece) (y : Cell) : Option Cell :=
  if y∈p.core then some y else none

inductive Shape (p : Piece) : Option Cell → Word → Prop
  | nil : Shape p none []
  | cons {q x y w} (start : Begin p q x) (hit : y∈p.core ∨ y∈p.outs)
      (tail : Shape p (after p y) w) : Shape p q ((x,y)::w)

def Physical (p : Piece) (loose : Bool) (w : Word) :=
  Shape p none w ∧ ∃ t, Play loose p.tiles w t ∧ Settled t

def Valid (p : Piece) (w : Word) := Physical p false w
def Paid (p : Piece) (w : Word) := Physical p true w ∧ w.length=amount p.tiles+2

inductive Visit (p : Piece) : Cell → Word → Cell → Prop
  | stop {x y} (out : y∈p.outs) (off : y∉p.core) : Visit p x [(x,y)] y
  | next {x y z w} (inside : y∈p.core) (tail : Visit p y w z) : Visit p x ((x,y)::w) z

inductive Visits (p : Piece) : List (Cell × Cell) → List Word → Prop
  | nil : Visits p [] []
  | cons {x y w calls parts} (entry : x∈p.ins) (run : Visit p x w y)
      (rest : Visits p calls parts) : Visits p ((x,y)::calls) (w::parts)

def join : List Word → Word
  | [] => []
  | w::ws => w ++ join ws

structure Mount where
  base : Cell
  flipX : Bool
  flipY : Bool
  deriving DecidableEq, Repr

def Mount.atCell (m : Mount) (p : Cell) : Cell :=
  (m.base.1+(if m.flipX then -p.1 else p.1),
   m.base.2+(if m.flipY then -p.2 else p.2))

def Mount.pair (m : Mount) (t : Cell × Cell) := (m.atCell t.1,m.atCell t.2)
def Mount.map (m : Mount) (w : Word) := w.map m.pair
def Mount.install (m : Mount) (p : Piece) : Piece :=
  ⟨p.core.map m.atCell,m.map p.tiles,p.ins.map m.atCell,p.outs.map m.atCell⟩

def tap : Piece := {
  core := [(0,0),(1,0),(0,1),(1,1)]
  ins := [(0,-1),(1,2),(2,0)]
  outs := [(-1,0),(2,1),(-1,1)]
  tiles := [((0,0),(0,-1)),((1,1),(1,2)),((1,0),(2,0)),((0,1),(1,0)),
    ((-1,0),(0,0)),((2,1),(1,1)),((-1,1),(0,1))]
}

def backup : Piece := {
  core := [(0,0),(1,0),(0,1),(1,1),(1,2)]
  ins := [(0,-1),(1,3),(2,0)]
  outs := [(-1,0),(2,2),(-1,1)]
  tiles := [((0,0),(0,-1)),((1,1),(1,1)),((1,0),(2,0)),((0,1),(1,0)),
    ((-1,0),(0,0)),((1,2),(1,3)),((2,2),(1,2)),((-1,1),(0,1))]
}

def clock : Piece := {
  core := [(0,0),(1,-1)]
  ins := [(-1,0),(0,-1)]
  outs := [(1,0),(0,1)]
  tiles := [((0,0),(-1,0)),((1,0),(0,-1)),((0,1),(0,0)),((1,-1),(1,-1))]
}

def cross : Piece := {
  core := [(0,0),(1,0),(0,1),(1,1)]
  ins := [(-1,1),(-1,0)]
  outs := [(2,0),(2,1)]
  tiles := [((0,0),(-1,0)),((0,1),(-1,1)),((1,1),(0,0)),((1,0),(0,1)),
    ((2,0),(1,0)),((2,1),(1,1))]
}

end MDVisit
