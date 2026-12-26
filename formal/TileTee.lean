-- SPDX-License-Identifier: MIT
import TileBlocks
/-!
三价点展开。北边是四根强制线，另两边各两根可选线。
编号 0 为中线，1、2、3 为平行线，4 为齿，5 为直通线，6、7 为两支。
-/
namespace Tiles.Blocks
open Face Coarse TileCharge
def qGate (r : Face) (s : Bool) :=
  head r s (20,24) (if s then 6 else 7) 4 0 (if s then 7 else 6)
def pGate (r : Face) (s : Bool) := head r s (36,16) 1 3 2 4

def socketBank (r : Face) (s : Bool) :=
  if s then four r 3 2 1 0 else four r 0 1 2 3

def tee (s : Bool) (r f g : Face) : Chart :=
  let east : Bool := if s then decide (r.gap g=3) else decide (r.gap f=1)
  let west : Bool := if s then decide (r.gap f=1) else decide (r.gap g=3)
  let lines : List Trace :=
    [⟨0,(20,0),[(20,24)]⟩,⟨1,(28,0),[(28,16),(36,16)]⟩,
     ⟨2,(36,0),[(36,16)]⟩,⟨3,(44,0),[(44,16),(36,16)]⟩,
     ⟨4,(20,24),[(36,24),(36,16)]⟩,
     if east then
       (if west then ⟨5,(64,36),[(0,36)]⟩ else ⟨5,(64,36),[(36,36),(36,64)]⟩)
     else ⟨5,(28,64),[(28,36),(0,36)]⟩,
     if east then ⟨if s then 7 else 6,(64,28),[(20,28),(20,24)]⟩
     else ⟨if s then 7 else 6,(36,64),[(36,28),(20,28),(20,24)]⟩,
     if west then ⟨if s then 6 else 7,(0,28),[(12,28),(12,24),(20,24)]⟩
     else ⟨if s then 6 else 7,(28,64),[(28,48),(12,48),(12,24),(20,24)]⟩]
  ⟨lines.map (move r s),[qGate r s,pGate r s],
    socketBank r s ++ two f 6 5 ++ two g 5 7,false⟩

def Triple (r f g : Face) := r≠f ∧ r≠g ∧ f≠g ∧ sweep r f g
instance (r f g : Face) : Decidable (Triple r f g) := by unfold Triple; infer_instance

set_option maxRecDepth 8000
set_option maxHeartbeats 20000000

theorem tee_ok {r f g : Face} (h : Triple r f g) (s : Bool) :
    (tee s r f g).ok=true := by
  cases r <;> cases f <;> cases g <;>
    first | (exfalso; revert h; decide)
          | (cases s <;> decide)
#print axioms tee_ok

end Tiles.Blocks

