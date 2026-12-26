-- SPDX-License-Identifier: MIT
-- 相邻交换排程导出的全部外部桥。表元素为该层发生交换的左列号。
-- 起点的 frame 是上框，终点的 frame 是下框。box 内 true 为主动带，false 为被动带。
import RibbonLayer
set_option maxHeartbeats 700000
namespace RibbonLayout.Bridge
open TileCharge Path

inductive Port where
  | frame (col : Nat)
  | box (row : Nat) (active : Bool)
  deriving DecidableEq, Repr

def Port.Valid (m count : Nat) : Port → Prop
  | .frame j => j<m
  | .box h _ => h<count

def Port.up : Port → Port
  | .frame j => .frame j
  | .box h b => .box (h+1) b

def Schedule (m : Nat) (cs : List Nat) := ∀ c∈cs, c+2≤m

def outCol (c : Nat) (active : Bool) := if active then c+1 else c
def outLeg (active : Bool) := if active then Leg.leaveA else Leg.leaveB

def first : List Nat → Nat → Port
  | [],j => .frame j
  | c::cs,j =>
    if j=c then .box 0 true
    else if j=c+1 then .box 0 false
    else (first cs j).up

def target : List Nat → Port → Port
  | cs,.frame j => first cs j
  | [],.box _ _ => .frame 0
  | c::cs,.box 0 b => (first cs (outCol c b)).up
  | _::cs,.box (h+1) b => (target cs (.box h b)).up

def col (cs : List Nat) (h : Nat) := (cs.get? h).getD 0
def sourceAt (i : Nat) (cs : List Nat) (k : Fin 4) : Port → Cell
  | .frame j => seam i j k
  | .box h b => if b then south (i+h) (col cs h) k else west (i+h) (col cs h) k
def targetAt (i : Nat) (cs : List Nat) (k : Fin 4) : Port → Cell
  | .frame j => bottomPort (i+cs.length) j k
  | .box h b => if b then north (i+h) (col cs h) k else eastPort (i+h) (col cs h) k

def source (cs : List Nat) (k : Fin 4) : Port → Cell
  | .frame j => topPort j k
  | .box h b => sourceAt 0 cs k (.box h b)
def sink (cs : List Nat) (k : Fin 4) := targetAt 0 cs k

-- 从第 i 条层缝出发，先遇到交换框就停，否则直达整条带的末端。
def run (k : Fin 4) : Nat → List Nat → Nat → Path
  | i,[],j => down (centerX j+offset k) (layerY i) (yBottom i)
  | i,c::cs,j =>
    if j=c then Leg.piece i c k .enterA
    else if j=c+1 then Leg.piece i c k .enterB
    else (Leg.piece i c k (.idle j)).join (run k (i+1) cs j)

def localPath (k : Fin 4) : Nat → List Nat → Port → Path
  | i,cs,.frame j => run k i cs j
  | i,[],.box _ _ => run k i [] 0
  | i,c::cs,.box 0 b =>
    (Leg.piece i c k (outLeg b)).join (run k (i+1) cs (outCol c b))
  | i,_::cs,.box (h+1) b => localPath k (i+1) cs (.box h b)

def wire (cs : List Nat) (k : Fin 4) : Port → Path
  | .frame j =>
    (down (centerX j+offset k) yTop (layerY 0)).join (run k 0 cs j)
  | .box h b => localPath k 0 cs (.box h b)

end RibbonLayout.Bridge
