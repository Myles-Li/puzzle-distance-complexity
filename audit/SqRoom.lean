-- SPDX-License-Identifier: MIT
-- 中心常数段和其余非零贡献互斥，余下任何块的逐项和不超过十九。
import SqSlots
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace SquareProjection
open SharedLine CubeGap
open WeightProjection (Bits Binary Pin fixed wire scan fit driven privatePins atSlot packVal rack scan_append scan_rack mem_rack mem_pair val_bound blockAt bit bit_low block_bit Wired slot_signal pack_join pack_fixed )

variable {m r t z : Nat} {x : Bits} {ps : List Pin}

def sidePins (m r : Nat) :=
    plusPins m r 3 (H m r+H m r)++minusPins m r 3 (H m r+H m r)++
      pairPins m r ++ gapPins m r

theorem side_off (r : Nat) (low : E m r≤z) (high : z<E m r+Q m) (x : Bits) :
    atSlot z x (sidePins m r)=0 := by
  apply silent
  intro p mem
  have := height m r; have := bigG m
  rw [sidePins,mem_pair,mem_pair,mem_pair] at mem
  rcases mem with ((plus|minus)|pair)|gap
  · obtain ⟨i,hi,rfl⟩ := plus_mem plus
    have := mark_band hi
    simp only [fixed,ap];omega
  · obtain ⟨i,hi,rfl⟩ := minus_mem minus
    have := xp_range hi r
    simp only [wire];omega
  · obtain ⟨i,j,hi,hj,rfl⟩ := pair_mem pair
    have := mark_band hi; have := mark_band hj
    simp only [fixed,ap];omega
  obtain ⟨i,j,h,hj,rfl⟩ := gap_mem gap
  have := gap_range h hj r
  simp only [wire];omega

theorem join_at (x : Bits) (z : Nat) (ps qs : List Pin) :
    atSlot z x (ps++qs)=atSlot z x ps+atSlot z x qs :=
  scan_append _ _ _

theorem dim_room (m r : Nat) : ∀ x, Binary m x → ∀ z, atSlot z x (dimTail m r)<base m r := by
  intro x hx z
  rw [dimTail,join_at,base_eq]
  have := plus_charge m r 1 0 z x
  have := minus_charge r 1 0 z hx
  omega

theorem k_room (m r t : Nat) : ∀ x, Binary m x → ∀ z, atSlot z x (kTail m r t)<base m r := by
  intro x hx z
  rw [kTail,join_at,base_eq]
  by_cases c : E m r≤z ∧ z<E m r+Q m
  · have off := side_off r c.1 c.2 x
    unfold sidePins at off
    rw [off,Nat.add_zero]
    exact block_bound _ _ _ _ _
  have off : atSlot z x (blockPins (Q m) (E m r) (6*t+3))=0 := by
    apply silent
    intro p mem eq
    have := block_mem mem
    omega
  rw [off,Nat.zero_add,join_at,join_at,join_at]
  have := plus_charge m r 3 (H m r+H m r) z x
  have := minus_charge r 3 (H m r+H m r) z hx
  have := square_charge m r z x
  have := gap_charge r z hx
  omega

end SquareProjection
#print axioms SquareProjection.dim_room
#print axioms SquareProjection.k_room

