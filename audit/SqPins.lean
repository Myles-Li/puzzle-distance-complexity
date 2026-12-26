-- SPDX-License-Identifier: MIT
-- 常数分块后重新验证整个二进制值恰好等于指定的尺寸与阈值。
import SqBlock
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace SquareProjection
open SharedLine CubeGap
open WeightProjection (Bits Binary Pin fixed wire scan fit driven privatePins atSlot packVal rack scan_append scan_rack mem_rack mem_pair val_bound blockAt bit bit_low block_bit Wired slot_signal pack_join pack_fixed )
variable {m r t i j : Nat} {p : Pin} {ps : List Pin}

def plusPins (m r c d : Nat) :=
  rack (fun i => [fixed (d+ap m r i) c]) m
def minusPins (m r c d : Nat) :=
  rack (fun i => [wire (d+xp m r i) c i]) m
def pairPins (m r : Nat) :=
  rack (fun i => plusPins m r 3 (H m r+ap m r i)) m
def gapPins (m r : Nat) :=
  rack (fun i => rack (fun j => if i<j then [wire (cp m r i j) 6 i] else []) m) m

def dimTail (m r : Nat) := plusPins m r 1 0++minusPins m r 1 0
def dimPins (m r : Nat) := fixed (H m r) 1::dimTail m r
def kTail (m r t : Nat) :=
  blockPins (Q m) (E m r) (6*t+3) ++
    (plusPins m r 3 (H m r+H m r)++minusPins m r 3 (H m r+H m r)++
      pairPins m r ++ gapPins m r)
def kPins (m r t : Nat) := fixed (3*H m r) 1::kTail m r t

theorem pack_plus (m r c d : Nat) (x : Bits) :
    packVal (base m r) x (plusPins m r c d)=c*(base m r^d*A m r) := by
  unfold packVal plusPins A
  rw [scan_rack,←total_mul,←total_mul]
  apply total_change
  intro i _
  simp [scan,fixed,Pin.val,Nat.pow_add,Nat.mul_assoc]

theorem pack_minus (m r c d : Nat) (x : Bits) :
    packVal (base m r) x (minusPins m r c d)=c*(base m r^d*X m r x) := by
  unfold packVal minusPins X
  rw [scan_rack,←total_mul,←total_mul]
  apply total_change
  intro i _
  simp [scan,wire,Pin.val,Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem pack_pair (m r : Nat) (x : Bits) :
    packVal (base m r) x (pairPins m r)=3*(P m r*(A m r*A m r)) := by
  unfold packVal pairPins
  rw [scan_rack]
  let a := A m r
  change _=3*(P m r*(a*total m (fun i => base m r^ap m r i)))
  rw [←total_mul,←total_mul,←total_mul]
  apply total_change
  intro i _
  rw [show scan _ (plusPins m r 3 (H m r+ap m r i))=_ from pack_plus m r 3 _ x]
  simp only [a,P,Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem pack_gap (m r : Nat) (x : Bits) :
    packVal (base m r) x (gapPins m r)=6*C m r x := by
  unfold packVal gapPins C
  rw [scan_rack,←total_mul]
  apply total_change
  intro i _
  rw [scan_rack,←total_mul]
  apply total_change
  intro j _
  split <;> simp [scan,mixed,wire,Pin.val,Nat.mul_assoc]

theorem pack_dim (m r : Nat) (x : Bits) :
    packVal (base m r) x (dimPins m r)=dim m r x := by
  simp [dimPins,dimTail,pack_fixed,pack_join,pack_plus,pack_minus,dim,P]

theorem pack_k (m r t : Nat) (ht : t<m) (x : Bits) :
    packVal (base m r) x (kPins m r t)=threshold m r t x := by
  rw [kPins,kTail,pack_fixed,pack_join,center_pack x ht,pack_join,pack_join,pack_join,
    pack_plus,pack_minus,pack_pair,pack_gap,Nat.pow_add,
    show 3*H m r=H m r+(H m r+H m r) by omega,Nat.pow_add,Nat.pow_add]
  simp only [threshold,high,P,U,Nat.one_mul,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  omega

end SquareProjection
#print axioms SquareProjection.pack_dim
#print axioms SquareProjection.pack_k

