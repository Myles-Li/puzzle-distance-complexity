-- SPDX-License-Identifier: MIT
import PortTable
import CornerBoxes

/-!
双端头首尾方向归约的静态接口。
只输入盘、管号、微块、标记、格点和交口坐标，不接收实际走法或其费用断言。
横向分支为 false，纵向为 true。主文第八节取 bias=0，单步差版取 M=0、bias=1。
-/
namespace Physical
open TileCharge

def corner0 : Cell := (0,0)
def along (i : Bool) (p : Cell) := if i then p.2 else p.1
def across (i : Bool) (p : Cell) := if i then p.1 else p.2
def coord (i : Bool) (x y : Int) : Cell := if i then (y,x) else (x,y)
def sideStep (i : Bool) := coord i 1 0

structure Head where
  U : Mark
  N : Mark

structure RootPlan where
  M : Nat
  bias : Nat
  t : Nat
  P : Nat
  Q : Bool → Nat
  rest : Junction.Tubes
  g : Junction.Net
  tube : Pipe
  corner : Cell → Bool
  head : Bool → Head
  body : List Mark
  sw : Switches

namespace RootPlan
def scale (d : RootPlan) := d.M + 1
def D (d : RootPlan) := 160*d.scale
def depth (d : RootPlan) := 1000*d.scale
def tip (d : RootPlan) (i : Bool) := 1900*d.scale + (if i then d.bias else 0)
def rate (d : RootPlan) := 16*d.D-9
def fixed (d : RootPlan) := d.rate*d.t
def allowance (d : RootPlan) := d.fixed + 2901*d.scale
def star (d : RootPlan) (i : Bool) := coord i ((d.tip i : Int)-1) 0
def ids (d : RootPlan) := d.P :: d.Q false :: d.Q true :: d.rest
def remaining (d : RootPlan) (i : Bool) := d.Q (!i) :: d.rest
def remote (d : RootPlan) : Pipe := fun p => if d.corner p then none else d.tube p
def marks (d : RootPlan) := [(d.head false).U,(d.head false).N,
  (d.head true).U,(d.head true).N] ++ d.body
def base (d : RootPlan) := 6*d.marks.length
def limit (d : RootPlan) := d.base + 2*d.allowance
def cost (d : RootPlan) (i : Bool) (vs : List Nat) :=
  d.base + 2*(d.fixed + d.depth + d.tip i + d.sw.distance vs d.body)
def trunk (d : RootPlan) (x : Cell) :=
  (d.depth : Int) ≤ x.1 ∧ (d.depth : Int) ≤ x.2 ∧ x.1 ≤ x.2+30 ∧ x.2 ≤ x.1+30
def branch (d : RootPlan) (i : Bool) (x : Cell) :=
  (d.tip i : Int)-2 ≤ along i x ∧ 0 ≤ across i x ∧ across i x ≤ 5
end RootPlan

variable {k : Nat}

-- 端帽与顶边、相邻块、最左列的静态关系。极端位置的所属块是 b 或 f，
-- 只需它在普通表中、未作开关、且门不在该格。
structure HeadStatic (d : RootPlan) (i : Bool) : Prop where
  corner : (d.head i).U.g = coord i (d.tip i) 0
  ub : (d.head i).U.lo = coord i (d.tip i) 0
  nb : (d.head i).N.lo = coord i ((d.tip i : Int)+2) 0
  own : ∀ y, y ∈ (d.head i).U.labels → d.tube y = some (d.Q i) ∧ d.corner y = true
  near : ∀ x y, x ∉ (d.head i).U.labels → x ∉ (d.head i).N.labels →
    y ∈ (d.head i).U.labels → Adj x y → d.tube x = none
  star : ∀ x, x ∉ (d.head i).U.labels → Adj x (d.star i) → d.tube x = none
  edge : ∀ x, d.corner x = true → d.tube x = some (d.Q i) →
    along i x = (d.tip i : Int) - 2 →
    ∃ m, m ∈ d.body ∧ d.sw.active m = false ∧ x ∈ m.labels ∧ x ≠ m.g ∧
       ∀ y, y ∈ m.labels → d.tube y = some (d.Q i)

structure RootStatic (d : RootPlan) (β : Pos k) (B : Board k) : Prop where
  home : emb β = corner0
  bias : d.bias ≤ 1
  total : d.ids.length = 3*d.t+2
  distinct : Junction.distinct d.ids
  free : d.tube corner0 = none
  fixed : ∀ p, d.tube (emb p) = none → B p = p
  square : ∀ m, m ∈ d.marks → Square B m
  covered : ∀ m, m ∈ d.marks → ∀ y, y ∈ m.labels → d.tube y ≠ none
  unique : Unique (coverList d.marks)
  known : ∀ y j, d.tube y = some j → j ∈ d.ids
  witness : ∀ j, j ∈ d.ids → ∃ m, m ∈ d.marks ∧ d.tube m.b = some j
  apart : Separated d.tube
  corner : ∀ p j, d.tube p = some j → MD corner0 p ≤ d.allowance+2 → d.corner p = true
  split : ∀ p q i j, d.tube p = some i → d.tube q = some j → i ≠ j →
    MD p q ≤ d.allowance+2 → d.corner p = d.corner q
  layout : ∀ x j, d.corner x = true → d.tube x = some j →
    (j = d.P ∧ d.trunk x) ∨ ∃ i, j = d.Q i ∧ d.branch i x
  caps : ∀ i, HeadStatic d i
  switches : Ready d.sw d.tube (emb β) d.body
  switch_away : ∀ m, m ∈ d.body → d.sw.active m = true → ∀ i, d.sw.pipe m ≠ d.Q i
  switch_main : ∀ m, m ∈ d.body → d.sw.active m = true → d.sw.pipe m ≠ d.P
  charts : ∃ pic : Picture d.remote d.g d.D (d.allowance+1),
    pic.direction d.sw d.body ∧
    (∀ v, pic.real v → ∀ i, d.Q i ∈ d.g.legs v → d.P ∈ d.g.legs v)

#print axioms RootStatic
#print axioms RootPlan.cost

end Physical
