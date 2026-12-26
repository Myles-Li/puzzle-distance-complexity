-- SPDX-License-Identifier: MIT
-- 逐项标注输入依赖，确保同一可变块只连接一根输入线。
import SqZones
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace SquareProjection
open SharedLine CubeGap
open WeightProjection (Bits Binary Pin fixed wire scan fit driven privatePins atSlot packVal rack scan_append scan_rack mem_rack mem_pair val_bound blockAt bit bit_low block_bit Wired slot_signal pack_join pack_fixed )
variable {m r t N i j k l d c z : Nat} {p : Pin} {ps : List Pin}

def tagged (m r : Nat) (p : Pin) :=
  match p.src with
  | none => Stable m r p.place
  | some i => Zone m r i p.place

theorem connected (tags : ∀ p, p∈ps → tagged m r p) : fit m ps ∧ privatePins ps := by
  have z (p : Pin) (mem : p∈ps) (i : Nat) (eq : p.src=some i) : Zone m r i p.place := by
    have h := tags _ mem
    rwa [tagged,eq] at h
  refine ⟨fun p mem i eq => (z p mem i eq).small,?_⟩
  intro p mem i src q hit place
  have h := z p mem i src
  cases e : q.src with
  | none =>
    have t := tags _ hit
    rw [tagged,e] at t
    exact False.elim (h.off (place ▸ t))
  | some k => exact congrArg some ((z q hit k e).unique h place)

theorem plus_mem (mem : p∈plusPins m r c d) : ∃ i, i<m ∧ p=fixed (d+ap m r i) c := by
  obtain ⟨i,hi,e⟩ := mem_rack mem
  exact ⟨_,hi,by simpa using e⟩
theorem minus_mem (mem : p∈minusPins m r c d) : ∃ i, i<m ∧ p=wire (d+xp m r i) c i := by
  obtain ⟨i,hi,e⟩ := mem_rack mem
  exact ⟨_,hi,by simpa using e⟩
theorem pair_mem (mem : p∈pairPins m r) :
    ∃ i j, i<m ∧ j<m ∧ p=fixed (H m r+ap m r i+ap m r j) 3 := by
  obtain ⟨i,hi,e⟩ := mem_rack mem
  obtain ⟨j,hj,q⟩ := plus_mem e
  exact ⟨i,j,hi,hj,q⟩
theorem gap_mem (mem : p∈gapPins m r) :
    ∃ i j, i<j ∧ j<m ∧ p=wire (cp m r i j) 6 i := by
  obtain ⟨i,_,h⟩ := mem_rack mem
  obtain ⟨j,hj,e⟩ := mem_rack h
  by_cases lt : i<j
  · exact ⟨i,j,lt,hj,by simpa [lt] using e⟩
  simp [lt] at e

theorem dim_tags (mem : p∈dimTail m r) : tagged m r p ∧ p.place<H m r := by
  have := height m r; have := sizeG m
  rcases mem_pair.mp mem with plus|minus
  · obtain ⟨i,hi,rfl⟩ := plus_mem plus
    have := mark_band hi
    simp only [tagged,Stable,fixed,ap]; omega
  obtain ⟨i,hi,rfl⟩ := minus_mem minus
  have := xp_range hi r
  simp only [tagged,wire,Nat.zero_add]
  exact ⟨.lo hi,by omega⟩

theorem k_tags (mem : p∈kTail m r t) : tagged m r p ∧ p.place<3*H m r := by
  have := height m r; have := sizeG m
  rw [kTail,mem_pair,mem_pair,mem_pair,mem_pair] at mem
  rcases mem with eq|(((plus|minus)|pair)|gap)
  · obtain ⟨zero,lo,hi⟩ := block_mem eq
    have := bigG m
    simp only [tagged,zero,Stable]; omega
  · obtain ⟨i,hi,rfl⟩ := plus_mem plus
    have := mark_band hi
    simp only [tagged,Stable,fixed,ap]; omega
  · obtain ⟨i,hi,rfl⟩ := minus_mem minus
    have := xp_range hi r
    exact ⟨Zone.hi hi,by simp only [wire];omega⟩
  · obtain ⟨i,j,hi,hj,rfl⟩ := pair_mem pair
    have := mark_band hi; have := mark_band hj
    simp only [tagged,Stable,fixed,ap]; omega
  obtain ⟨i,j,lt,hj,rfl⟩ := gap_mem gap
  have := gap_range lt hj r
  exact ⟨Zone.gap j lt hj,by simp only [wire];omega⟩
end SquareProjection
#print axioms SquareProjection.connected
#print axioms SquareProjection.k_tags
