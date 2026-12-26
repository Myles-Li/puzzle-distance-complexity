-- SPDX-License-Identifier: MIT
-- 交换网几何拼接接口。只在最后一步按逻辑弧方向翻转折线。
import RibbonCoreValid
import RibbonFrame
import RibbonFull
namespace RibbonLayout.Scene
open TileCharge

inductive Place (X C : Type) where
  | frame (v : FrameVertex X C)
  | box (i : Nat) (v : Core.Vertex)
  deriving DecidableEq

inductive Piece (X C : Type) where
  | frame (e : FrameArc X C)
  | box (i : Nat) (e : Core.Arc)
  | bridge (s : Bridge.Port) (k : Fin 4)
  deriving DecidableEq

variable {X C : Type} (a : FrameDrawing X C) (cs : List Nat)

def Place.ok (n : Nat) : Place X C → Prop
  | .frame _ => True
  | .box i _ => i<n

def Piece.ok (m n : Nat) : Piece X C → Prop
  | .frame _ => True
  | .box i e => i<n ∧ Core.Internal e
  | .bridge s _ => s.Valid m n

def loc : Place X C → Cell
  | .frame v => a.loc v
  | .box i v => Core.point (center i (Bridge.col cs i)) v

def line : Piece X C → Path
  | .frame e => a.edge e
  | .box i e => Core.route (center i (Bridge.col cs i)) e
  | .bridge s k => Bridge.full cs k s

structure Valid (m : Nat) : Prop where
  vertices : ∀ v : Place X C, v.ok cs.length → InBox (frameBound m cs.length) (loc a cs v)
  off : ∀ v : Place X C, v.ok cs.length → loc a cs v ≠ origin
  unique : ∀ v w : Place X C, v.ok cs.length → w.ok cs.length → loc a cs v = loc a cs w → v = w
  simple : ∀ e : Piece X C, e.ok m cs.length → (line a cs e).Simple
  bounds : ∀ e : Piece X C, e.ok m cs.length → ∀ x, (line a cs e).Has x → InBox (frameBound m cs.length) x
  inner : ∀ e : Piece X C, e.ok m cs.length → ∀ x, (line a cs e).Interior x →
    x ≠ origin ∧ ∀ v : Place X C, v.ok cs.length → x ≠ loc a cs v
  meet : ∀ e f : Piece X C, e.ok m cs.length → f.ok m cs.length →
    ∀ x, (line a cs e).Has x → (line a cs f).Has x → e ≠ f →
      (line a cs e).End x ∧ (line a cs f).End x
  owner : ∀ e f : Piece X C, e.ok m cs.length → f.ok m cs.length →
    ∀ x y, (line a cs e).At x y → (line a cs f).At x y → e = f

end RibbonLayout.Scene

