-- SPDX-License-Identifier: MIT
-- 数值与接线列表的精确恒等式。常量项允许共用块，无需逐个分开。
import QWireLane
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace WeightProjection
open SharedLine CubeGap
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
  fixed (E m r) (6*t+3)::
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

theorem pack_join (B : Nat) (x : Bits) (l t : List Pin) :
    packVal B x (l++t)=packVal B x l+packVal B x t := scan_append _ _ _

theorem pack_fixed (B : Nat) (x : Bits) (j c : Nat) (t : List Pin) :
    packVal B x (fixed j c::t)=c*B^j+packVal B x t := rfl

theorem pack_dim (m r : Nat) (x : Bits) :
    packVal (base m r) x (dimPins m r)=dim m r x := by
  simp [dimPins,dimTail,pack_fixed,pack_join,pack_plus,pack_minus,dim,P]

theorem pack_k (m r t : Nat) (x : Bits) :
    packVal (base m r) x (kPins m r t)=threshold m r t x := by
  rw [kPins,kTail,pack_fixed,pack_fixed,pack_join,pack_join,pack_join,
    pack_plus,pack_minus,pack_pair,pack_gap,Nat.pow_add,
    show 3*H m r=H m r+(H m r+H m r) by omega,Nat.pow_add,Nat.pow_add]
  simp only [threshold,high,P,U,Nat.one_mul,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  omega

end WeightProjection
#print axioms WeightProjection.pack_dim
#print axioms WeightProjection.pack_k
