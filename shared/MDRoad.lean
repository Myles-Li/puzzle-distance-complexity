-- SPDX-License-Identifier: MIT
-- 直达段从入口出发，沿内部格序列到达出口。每张牌以它的前一格为目标。
import MDTrailWord
namespace MDJoin
open MDVisit

def roadTiles (a : Cell) : List Cell → Cell → Stock
  | [], b => [(b,a)]
  | x::xs, b => (x,a)::roadTiles x xs b

def road (a : Cell) (mid : List Cell) (b : Cell) : Piece :=
  { core := mid, ins := [a], outs := [b], tiles := roadTiles a mid b }

end MDJoin
