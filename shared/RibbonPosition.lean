-- SPDX-License-Identifier: MIT
-- A/B 逻辑地址与画面地址。A 为 true，B 为 false。
import RibbonNames
import RibbonScene
namespace Weave
open RibbonLayout Scene

variable {X C : Type}
def down (k : Lane) : Bool := k.val % 2 == 0
def reverseLane (k : Lane) : Lane := ⟨3-k.val,by omega⟩
def orderLane (a t : Bool) : Lane :=
  if t then (if a then 3 else 2) else (if a then 1 else 0)

def place (a : Bool) : Spot X C → Place X C
  | .base (.main v) => .frame (if a then mainIn v else mainOut v)
  | .base (.aux j t) => .frame (if a then .auxIn (j,t) else .auxOut (j,t))
  | .pivot i k => .box i (.pivot k (a != down k))
  | .cap (.frame z) b t => .frame (if b then .north z (orderLane a t)
                                     else .south z (reverseLane (orderLane a t)))
  | .cap (.wing i k) b t =>
    .box i (.wing k (!b) (if down k then orderLane a t else reverseLane (orderLane a t)))

def active (n : Nat) : Spot X C → Prop
  | .pivot i _ | .cap (.wing i _) _ _ => i < n
  | _ => True

def freePiece : Piece X C → Prop
  | .frame (.link _) | .frame (.backAux _) => False
  | .frame _ => True
  | .box _ (.turn ..) | .box _ (.side ..) => True
  | _ => False

structure Route (X C : Type) where
  piece : Piece X C
  back : Bool

def Route.path (r : Route X C) (a : FrameDrawing X C) (cs : List Nat) :=
  let p := line a cs r.piece
  if r.back then p.rev else p

end Weave

