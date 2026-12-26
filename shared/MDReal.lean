-- SPDX-License-Identifier: MIT
-- 稀疏牌表转换为真实逐牌盘。输入从零起按横纵，真实盘从一起按行列。
-- 两轴反向并同时换目标编号，故输入空格 (0,0) 的标准目标是 (n,n)。
import MDTrailWord
import GeoMetric

namespace MDJoin
open MDVisit Belt.Reversed

structure BoardOK (n : Nat) (s : Stock) : Prop where
  pos : 0<n
  sourceFresh : MDScene.Fresh (s.map Prod.fst)
  targetFresh : MDScene.Fresh (s.map Prod.snd)
  same : ∀ p, p∈s.map Prod.fst ↔ p∈s.map Prod.snd
  fit : ∀ p, p∈s.map Prod.fst → MDScene.inside n p
  clear : (0,0)∉s.map Prod.fst

def turn (n : Nat) (p : Cell) : Cell := ((n:Int)-p.2,(n:Int)-p.1)
def home (n : Nat) (i : Number n) := turn n (cell n i)

-- 牌按目标格命名。未列出的目标格使用归位牌。
def locate : Stock → Cell → Cell
  | [],z => z
  | (x,y)::s,z => if y=z then x else locate s z

def board (n : Nat) (s : Stock) : Normal n :=
  (fun i => turn n (locate s (home n i)),(n,n))

end MDJoin
