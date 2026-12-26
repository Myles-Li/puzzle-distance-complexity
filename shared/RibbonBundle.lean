-- SPDX-License-Identifier: MIT
-- 匹配弧按从上到下或从东到西的有向带记录。
-- 0/2 号线顺着带走，1/3 号线逆着带走。上端为 true，下端为 false。
import RibbonSweep
import RibbonPosition
namespace Weave
open RibbonLayout
variable {X C : Type}

def tipAt (u : Tip C) (b : Bool) (k : Lane) : Spot X C :=
  match u with
  | .cap p => .cap p b (if b then decide (2 ≤ k.val) else decide (k.val < 2))
  | .pivot i => .pivot i k

def matchB (u v : Tip C) (k : Lane) : Spot X C :=
  if down k then tipAt u true k else tipAt v false k

def matchA (u v : Tip C) (k : Lane) : Spot X C :=
  if down k then tipAt v false k else tipAt u true k

def Bundle (R : Spot X C → Spot X C → Prop) (u v : Tip C) :=
  ∀ k, R (matchB u v k) (matchA u v k)

def frameNext (u : FrameSpec X C) : Bosboom.Node X C → Bosboom.Node X C
  | .main x => .main (u.order.next x)
  | .aux j t => .aux j (Bosboom.pred t)

abbrev Connected (u : FrameSpec X C) (cs : List Nat) :=
  Road u.topColumn u.botColumn u.columns cs

inductive Firm (u : FrameSpec X C) (cs : List Nat) : Spot X C → Spot X C → Prop where
  | frame (n : Bosboom.Node X C) : Firm u cs (.base n) (.base (frameNext u n))
  | through {p q : Tip C} (h : Connected u cs p q) (k : Lane) :
      Firm u cs (matchB p q k) (matchA p q k)
  | inside {i : Nat} (hi : i < cs.length) (j : Fin 3) (k : Lane) :
      Firm u cs
        (matchB (.cap (.wing i (Core.high j))) (.cap (.wing i (Core.low j))) k)
        (matchA (.cap (.wing i (Core.high j))) (.cap (.wing i (Core.low j))) k)
end Weave

