-- SPDX-License-Identifier: MIT
-- 以宽度乘三次误差作上界，不用实数对数。r 为正整数，间隙至少 n^(3−1/r)。
import SqOutput
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
noncomputable section
namespace SquareProjection
open WeightProjection (Bits Binary pow2_lower)
variable {m r T t a n : Nat} {x : Bits}

def top (m r : Nat) := pitch m r*H m r
def gapBit (m r : Nat) := pitch m r*E m r

theorem posTop (m r : Nat) : 256≤top m r := by
  have h := (height m r).1
  have := sizeG m
  have high := Nat.mul_le_mul (show 8≤pitch m r by unfold pitch; omega)
    (show 192≤H m r by omega)
  exact Nat.le_trans (by decide) high

theorem gapTop (m r : Nat) :
    gapBit m r + pitch m r*(32*G m)=3*top m r ∧
    6*(pitch m r*(32*G m))≤top m r := by
  obtain ⟨h,_,e⟩ := height m r
  have scale := Nat.mul_le_mul_left (pitch m r) h
  unfold gapBit top
  rw [←Nat.mul_add,e,Nat.mul_left_comm (pitch m r) 3]
  constructor
  · rfl
  rw [Nat.mul_left_comm 6 (pitch m r),←Nat.mul_assoc 6]
  exact scale

theorem largeGap (m r : Nat) : 2*(top m r+1)+top m r/2≤gapBit m r := by
  have := posTop m r; have := gapTop m r
  omega

theorem gapPromise (m r : Nat) (pos : 1≤r) :
    (top m r+1)*(3*r-1) ≤ gapBit m r*r := by
  let cost := pitch m r*(32*G m)
  have first : gapBit m r+cost=3*top m r := (gapTop m r).1
  have room : cost*r+3*r≤top m r := by
    have large := Nat.mul_le_mul_right r (sizeG m)
    rw [Nat.one_mul] at large
    have eq : H m r=(64*G m)*r+192*G m := by
      rw [H,Nat.add_mul,Nat.mul_right_comm 8 r,←Nat.mul_assoc 8,←Nat.mul_assoc 24]
    rw [top,eq]
    simp only [cost,pitch,Nat.mul_add,Nat.mul_assoc]
    omega
  have eq : (gapBit m r+cost)*r=3*top m r*r := congrArg (fun z => z*r) first
  rw [Nat.add_mul,Nat.mul_comm 3 (top m r),Nat.mul_assoc (top m r) 3 r] at eq
  have lhs : (top m r+1)*(3*r-1)+top m r+1=top m r*(3*r)+3*r := by
    rw [Nat.add_assoc,← Nat.mul_succ,Nat.succ_eq_add_one (3*r-1),Nat.sub_add_cancel (by omega : 1≤3*r),Nat.succ_mul]
  omega

theorem powTable (p : Nat) (big : 20≤p) : 8322*(p+1)≤2^p := by
  induction big with
  | refl => decide
  | @step p _ ih => rw [Nat.pow_succ 2 p]; omega

theorem coeffTable (big : 256≤T) : 4161*(T+1)≤2^(T/2) := by
  have := powTable (T/2) (by omega); omega

theorem top_shape (m r : Nat) :
    P m r=2^top m r ∧ U m r=2^gapBit m r := by
  simp only [P,U,base,top,gapBit,Nat.pow_mul, and_self]

theorem dim_window (r : Nat) (hx : Binary m x) :
    256≤dim m r x ∧ dim m r x<2^(top m r+1) ∧
    SizeGate.width (dim m r x)=top m r+1 := by
  obtain ⟨lo,hi,len⟩ := (dim_output m r).2 x hx
  rw [(top_shape m r).1] at lo hi
  have := pow2_lower (top m r)
  have := posTop m r
  exact ⟨by omega,by rw [Nat.pow_succ]; omega,len⟩

end SquareProjection
#print axioms SquareProjection.gapPromise
#print axioms SquareProjection.dim_window

