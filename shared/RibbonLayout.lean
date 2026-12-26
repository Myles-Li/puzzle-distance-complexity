-- SPDX-License-Identifier: MIT
-- 三次图整数正交接口。坐标 x 向右、y 向下。false 是 B，true 是 A。
-- 根的强制弧固定从 (0,0) 向东。B(none) 仅接两条可选弧。
import Cubic
import TileCharge
namespace RibbonLayout
open DirectedTRVB DirectedTRVB.Cubic TileCharge

def origin : Cell := (0,0)
def east : Cell := (1,0)

structure Path where
  len : Nat
  pos : Nat → Cell

namespace Path
def start (p : Path) := p.pos 0
def finish (p : Path) := p.pos p.len
def first (p : Path) := p.pos 1
def last (p : Path) := p.pos (p.len - 1)
def Has (p : Path) (x : Cell) := ∃ i, i ≤ p.len ∧ p.pos i = x
def Interior (p : Path) (x : Cell) := ∃ i, 0 < i ∧ i < p.len ∧ p.pos i = x
def At (p : Path) (x y : Cell) :=
  ∃ i, i < p.len ∧ ((p.pos i = x ∧ p.pos (i+1) = y) ∨
                    (p.pos i = y ∧ p.pos (i+1) = x))
def End (p : Path) (x : Cell) := x = p.start ∨ x = p.finish
structure Simple (p : Path) : Prop where
  pos : 0 < p.len
  step : ∀ i, i < p.len → Adj (p.pos i) (p.pos (i+1))
  inj : ∀ i j, i ≤ p.len → j ≤ p.len → p.pos i = p.pos j → i = j
end Path

def InBox (m : Int) (x : Cell) := 0 ≤ x.1 ∧ x.1 < m ∧ 0 ≤ x.2 ∧ x.2 < m

structure Drawing (W : Type) where
  loc : Point W → Cell
  edge : Link W → Path

namespace Drawing
variable {W : Type}
def beginAt (a : Drawing W) : Link W → Cell
  | .rigid none => origin
  | .rigid (some w) => a.loc (some w,false)
  | .free e => a.loc (e.1,true)

-- 两条不同弧不能共用单位边，且只能在各自端点相遇。
structure Valid (a : Drawing W) (d : Digraph W) (m : Int) : Prop where
  vertices : ∀ v, InBox m (a.loc v)
  off : ∀ v, a.loc v ≠ origin
  unique : ∀ v w, a.loc v = a.loc w → v = w
  simple : ∀ e, (a.edge e).Simple
  bounds : ∀ e x, (a.edge e).Has x → InBox m x
  head : ∀ e, (a.edge e).start = a.beginAt e
  tail : ∀ e, (a.edge e).finish = a.loc (Cubic.dst d e)
  root : (a.edge (.rigid none)).first = east
  inner : ∀ e x, (a.edge e).Interior x → x ≠ origin ∧ ∀ v, x ≠ a.loc v
  meet : ∀ e f x, (a.edge e).Has x → (a.edge f).Has x → e ≠ f →
    (a.edge e).End x ∧ (a.edge f).End x
  owner : ∀ e f x y, (a.edge e).At x y → (a.edge f).At x y → e = f

-- 根的循环次序取西、北、东。其他位置不指定方向。
structure RootOrder (a : Drawing W) : Prop where
  west : (a.edge (.rigid none)).last =
    ((a.loc (none,true)).1-1,(a.loc (none,true)).2)
  north : (a.edge (.free (none,false))).first =
    ((a.loc (none,true)).1,(a.loc (none,true)).2-1)
  right : (a.edge (.free (none,true))).first =
    ((a.loc (none,true)).1+1,(a.loc (none,true)).2)
end Drawing
end RibbonLayout

