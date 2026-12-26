-- SPDX-License-Identifier: MIT
-- 交换矩形的统一坐标。层号、列号从 0 开始，四线按坐标增加顺序。
import RibbonLayout
namespace RibbonLayout
open TileCharge

def H : Int := 400
def centerX (col : Nat) : Int := 200 + 100 * (col : Int)
def offset (lane : Fin 4) : Int := 12 * (lane.val : Int) - 18
def yTop : Int := 100
def yBottom (count : Nat) : Int := 300 + H * (count : Int)
def layerY (i : Nat) : Int := 200 + H * (i : Int)
def center (i col : Nat) : Cell := (centerX col + 50,layerY i + 200)

def north (i col : Nat) (k : Fin 4) : Cell :=
  ((center i col).1 + offset k,(center i col).2 - 30)
def south (i col : Nat) (k : Fin 4) : Cell :=
  ((center i col).1 + offset k,(center i col).2 + 30)
def west (i col : Nat) (k : Fin 4) : Cell :=
  ((center i col).1 - 30,(center i col).2 + offset k)
def eastPort (i col : Nat) (k : Fin 4) : Cell :=
  ((center i col).1 + 30,(center i col).2 + offset k)

def topPort (col : Nat) (k : Fin 4) : Cell := (centerX col + offset k,yTop)
def bottomPort (count col : Nat) (k : Fin 4) : Cell :=
  (centerX col + offset k,yBottom count)

def core (i col : Nat) (p : Cell) :=
  (center i col).1 - 30 ≤ p.1 ∧ p.1 ≤ (center i col).1 + 30 ∧
  (center i col).2 - 30 ≤ p.2 ∧ p.2 ≤ (center i col).2 + 30

theorem offset_bound (k : Fin 4) : -18 ≤ offset k ∧ offset k ≤ 18 := by
  unfold offset
  omega
end RibbonLayout

