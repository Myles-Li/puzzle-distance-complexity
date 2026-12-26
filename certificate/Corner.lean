-- SPDX-License-Identifier: MIT
-- 双端头静态坐标与所选分支的单格线路。端头处于第 i 轴的第 e 格。
import MacroPath
import RootInterface

namespace Upper.Corner
open TileCharge Physical Units

def loc (e : Int) (i : Bool) (x y : Int) := coord i (e+x) y

def flipMark (i : Bool) (m : Mark) : Mark :=
  if i then ⟨(m.lo.2,m.lo.1),m.fy,m.fx,!m.rev⟩ else m

def stamp (e : Int) (i : Bool) (x y : Int) (a b : Bool) :=
  flipMark i (tile (e+x,y) a b)

def U (e : Int) (i : Bool) := stamp e i 0 0 false false
def N (e : Int) (i : Bool) := stamp e i 2 0 false true
def H (e : Int) (i : Bool) := stamp e i 2 4 false false
def G (e : Int) (i : Bool) := stamp e i 0 4 true false
def F (e : Int) (i : Bool) := stamp e i (-2) 4 true false
def B (e : Int) (i : Bool) := stamp e i (-2) 2 true true

def head (e : Int) (i : Bool) : Head := ⟨U e i,N e i⟩
def leaves (e : Int) (i : Bool) := [H e i,G e i,F e i,B e i]
def capMarks (e : Int) (i : Bool) := U e i :: leaves e i
def shell (e : Int) (i : Bool) : Net := (capMarks e i).map Unit.box

-- 靠根一端通过根线触及 U，远端另外使用两格。N 从属于管身。
def stars (e : Int) (i : Bool) : Net := [.dot (loc e i (-1) 1),.dot (loc e i (-1) 0)]
def extras (e : Int) (i remote : Bool) : Net := if remote then stars e i else []
def surround (e : Int) (i remote : Bool) := shell e i ++ extras e i remote

-- P 的北门、左门与西北大格顺时针拼圈一致。
def fork (d : Int) (i : Bool) := d + if i then 1 else 2
def trunkDoor (d : Int) (i : Bool) := coord i (fork d i) d
def stem (i : Bool) := fun x => coord i x 0
def spur (d : Int) (i : Bool) := fun y => coord i (fork d i) y

def arms (d e : Int) (i : Bool) :=
  Strip.line (stem i) 0 e ++ Strip.line (spur d i) 0 d

def root (d e : Int) (i : Bool) : Net := .dot corner0 :: arms d e i

theorem stamp_lo (e : Int) (i : Bool) (x y : Int) (a b : Bool) :
    (stamp e i x y a b).lo = loc e i x y := by cases i <;> rfl

theorem stamp_gate (e : Int) (i : Bool) (x y : Int) (a b : Bool) :
    (stamp e i x y a b).g = loc e i (x + bit a) (y + bit b) := by
  cases i <;> simp [stamp,flipMark,tile,Mark.g,loc,coord] <;> omega

end Upper.Corner
