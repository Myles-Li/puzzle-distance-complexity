-- SPDX-License-Identifier: MIT
-- 带级排程证书。活动带逐个越过右侧的带，当前段终于下框时交给下一相。
import RibbonNames
import RibbonBridge
namespace Weave
open RibbonLayout.Bridge
variable {C : Type}

inductive Tip (C : Type) where
  | cap (p : Tag C)
  | pivot (i : Nat)
  deriving DecidableEq

def station (column : Ribbon.Port C → Nat) : Tip C → Port
  | .cap (.frame z) => .frame (column z)
  | .cap (.wing i _) => .box i false
  | .pivot i => .box i true

def eligible (b : Bool) : Tip C → Prop
  | .cap (.wing _ k) => k = if b then 0 else 3
  | _ => True

structure Road (top bottom : Ribbon.Port C → Nat) (m : Nat) (cs : List Nat)
    (u v : Tip C) : Prop where
  valid : (station top u).Valid m cs.length
  goes : target cs (station top u) = station bottom v
  left : eligible true u
  right : eligible false v

def lower : Nat → List (Band C) → List (Band C)
  | _,[] => []
  | i,(_,d)::r => (.wing i 0,d) :: lower (i+1) r

variable (J : Tip C → Tip C → Prop)
inductive Roll : Nat → Tip C → Tag C → List (Band C) → Prop where
  | stop {i u z} (finish : J u (.cap z)) : Roll i u z []
  | step {i u z x y r} (active : J u (.pivot i)) (passive : J (.cap x) (.cap (.wing i 3)))
      (more : Roll (i+1) (.pivot i) z r) : Roll i u z ((x,y)::r)

inductive Sweep : Nat → Ribbon.Script → List (Band C) → Prop where
  | done {i} : Sweep i .done []
  | place {i s} {l : List (Band C)} {u z r} (step : Roll J i (.cap u) z r)
      (more : Sweep (i+r.length) s (l ++ lower i r)) :
      Sweep i (.place l.length r.length s) (l ++ (u,z) :: r)

def straight (z : Ribbon.Port C) : Band C := (.frame z,.frame z)
end Weave

