-- SPDX-License-Identifier: MIT
import RibbonCoords
import RibbonCircuit

/-! 有向三次图的外框。A 是入口，B 是出口。主位置 v 的出口是
    B(main (o.next v))，第 i 节的外侧出口是 B(aux j (pred i))。
    端口均按物理横坐标从左到右编号，北侧 B A B A，南侧 A B A B。 -/
namespace RibbonLayout
open TileCharge Bosboom Ribbon
variable {X C : Type}

inductive FrameVertex (X C : Type) where
  | varIn (x : X) | varOut (x : X)
  | segIn (z : Port C) | segOut (z : Port C)
  | auxIn (z : Port C) | auxOut (z : Port C)
  | north (z : Port C) (lane : Fin 4)
  | south (z : Port C) (lane : Fin 4)
  deriving DecidableEq

inductive FrameArc (X C : Type) where
  | link (v : Main X C)
  | outer (x : X) | entry (x : X)
  | topBack (z : Port C) | topMid (z : Port C)
  | topReverse (z : Port C) | topNext (z : Port C)
  | botEntry (z : Port C) | botBack (z : Port C)
  | botMid (z : Port C) | botReverse (z : Port C) | botEnd (z : Port C)
  | startAux (z : Port C) | returnAux (z : Port C)
  | crossAux (z : Port C) | backAux (z : Port C)
  deriving DecidableEq

def mainIn : Main X C → FrameVertex X C
  | .var x => .varIn x
  | .seg j i => .segIn (j,i)
def mainOut : Main X C → FrameVertex X C
  | .var x => .varOut x
  | .seg j i => .segOut (j,i)

structure FrameSpec (X C : Type) where
  root : X
  order : Order X C
  owner : Port C → X
  initial : X → Port C
  later : Port C → Option (Port C)
  topColumn : Port C → Nat
  botColumn : Port C → Nat
  columns : Nat

namespace FrameSpec
variable [DecidableEq X] [DecidableEq C] (u : FrameSpec X C)

def head : FrameArc X C → Option (FrameVertex X C)
  | .link v => if v=.var u.root then none else some (mainOut (u.order.prev v))
  | .outer x | .entry x => some (.varIn x)
  | .topBack z | .topMid z => some (.north z 1)
  | .topReverse z | .topNext z => some (.north z 3)
  | .botEntry z | .startAux z => some (.segIn z)
  | .botBack z | .botMid z => some (.south z 2)
  | .botReverse z | .botEnd z => some (.south z 0)
  | .returnAux z | .crossAux z => some (.auxIn z)
  | .backAux z => some (.auxOut z)

def tail : FrameArc X C → FrameVertex X C
  | .link v => mainIn v
  | .outer x => .varOut x
  | .entry x => .north (u.initial x) 0
  | .topBack z => .north z 0
  | .topMid z | .topReverse z => .north z 2
  | .topNext z => match u.later z with
    | none => .varOut (u.owner z)
    | some v => .north v 0
  | .botEntry z | .botBack z => .south z 3
  | .botMid z | .botReverse z => .south z 1
  | .botEnd z | .returnAux z => .segOut z
  | .startAux z | .crossAux z => .auxOut z
  | .backAux z => .auxIn (z.1,pred z.2)

end FrameSpec

structure FrameDrawing (X C : Type) where
  loc : FrameVertex X C → Cell
  edge : FrameArc X C → Path

def frameBound (columns count : Nat) : Int := 500+100*(columns:Int)+H*(count:Int)
def belt (columns count : Nat) (p : Cell) : Prop :=
  (p.1 ≤ 200+100*(columns:Int) ∧ yTop < p.2 ∧ p.2 < yBottom count) ∨
  ∃ j : Nat, j<columns ∧ ∃ i : Fin 4, p=topPort j i ∨ p=bottomPort count j i

namespace FrameDrawing
variable [DecidableEq X] [DecidableEq C] (a : FrameDrawing X C)
def startAt (u : FrameSpec X C) (e : FrameArc X C) :=
  match u.head e with | none => origin | some v => a.loc v

structure Valid (u : FrameSpec X C) (count : Nat) : Prop where
  vertices : ∀ v, InBox (frameBound u.columns count) (a.loc v)
  off : ∀ v, a.loc v ≠ origin
  unique : ∀ v w, a.loc v = a.loc w → v = w
  simple : ∀ e, (a.edge e).Simple
  bounds : ∀ e x, (a.edge e).Has x → InBox (frameBound u.columns count) x
  head : ∀ e, (a.edge e).start = a.startAt u e
  tail : ∀ e, (a.edge e).finish = a.loc (u.tail e)
  inner : ∀ e x, (a.edge e).Interior x → x ≠ origin ∧ ∀ v, x ≠ a.loc v
  meet : ∀ e f x, (a.edge e).Has x → (a.edge f).Has x → e ≠ f →
    (a.edge e).End x ∧ (a.edge f).End x
  owner : ∀ e f x y, (a.edge e).At x y → (a.edge f).At x y → e = f
  avoid : ∀ e x, (a.edge e).Interior x → ¬belt u.columns count x
  clear : ∀ v, ¬((a.loc v).1 ≤ 200+100*(u.columns:Int) ∧ yTop < (a.loc v).2 ∧
    (a.loc v).2 < yBottom count)
  up : ∀ z i, a.loc (.north z i)=topPort (u.topColumn z) i
  down : ∀ z i, a.loc (.south z i)=bottomPort count (u.botColumn z) i
  root : (a.edge (.link (.var u.root))).first = east
  west : (a.edge (.link (.var u.root))).last =
    ((a.loc (.varIn u.root)).1-1,(a.loc (.varIn u.root)).2)
  north : (a.edge (.outer u.root)).first =
    ((a.loc (.varIn u.root)).1,(a.loc (.varIn u.root)).2-1)
  right : (a.edge (.entry u.root)).first =
    ((a.loc (.varIn u.root)).1+1,(a.loc (.varIn u.root)).2)

end FrameDrawing
end RibbonLayout
