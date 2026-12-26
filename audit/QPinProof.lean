-- SPDX-License-Identifier: MIT
-- 对每类输出项证明位置和唯一输入，确立接线投影及固定总长。
import QPinZones
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace WeightProjection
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
  rw [kTail,List.mem_cons,mem_pair,mem_pair,mem_pair] at mem
  rcases mem with eq|(((plus|minus)|pair)|gap)
  · subst p; simp only [tagged,fixed,Stable]; omega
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
end WeightProjection

namespace WeightProjection
variable {m r N t : Nat} {ps : List Pin} {x : Bits}

theorem outputs {v : Bits → Nat} (first : Stable m r N)
    (rest : ∀ p, p∈ps → tagged m r p ∧ p.place<N)
    (room : mass (fixed N 1::ps)<base m r)
    (shape : ∀ x, packVal (base m r) x (fixed N 1::ps)=v x) :
    Wired m v ∧
    (∀ x, Binary m x → base m r^N≤v x ∧ v x<2*base m r^N ∧
      SizeGate.width (v x)=pitch m r*N+1) := by
  have taggedAll : ∀ p, p∈fixed N 1::ps → tagged m r p := by
    intro p hp
    rcases List.mem_cons.mp hp with eq|mem
    · subst p;exact first
    exact (rest _ mem).1
  obtain ⟨ok,w⟩ := connected taggedAll
  constructor
  · have tail := wire_bits ok w (pitch m r) (by unfold pitch;omega) room
    rw [show (fun x => packVal (2^pitch m r) x (fixed N 1::ps))=v from funext shape] at tail
    exact tail
  intro x hx
  have small : mass ps<base m r :=
    Nat.lt_of_le_of_lt (show mass ps≤mass (fixed N 1::ps) from Nat.le_add_left _ _) room
  have bound := pack_bound hx (ps:=ps) (fun p h => ok p (List.mem_cons_of_mem _ h))
    (base_pos m r) small (N:=N) (fun p h => (rest _ h).2)
  have eq := shape x
  rw [pack_fixed,Nat.one_mul] at eq
  have lo : base m r^N≤v x := by omega
  have hi : v x<2*base m r^N := by omega
  refine ⟨lo,hi,?_⟩
  rw [base,←Nat.pow_mul] at lo hi
  have nz : v x≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo)
  have lower := (Nat.le_log2 nz).mpr lo
  have upper := (Nat.log2_lt nz).mpr
    (show v x<2^(pitch m r*N+1) by rw [Nat.pow_succ];omega)
  unfold SizeGate.width
  omega

theorem dim_output (m r : Nat) : Wired m (dim m r) ∧
    ∀ x, Binary m x → P m r≤dim m r x ∧ dim m r x<2*P m r ∧
      SizeGate.width (dim m r x)=pitch m r*H m r+1 := by
  apply outputs (ps:=dimTail m r) (N:=H m r) _ (fun _ h => dim_tags h)
    (dim_room m r) (pack_dim m r)
  have := height m r
  unfold Stable; omega

theorem k_output (r : Nat) (ht : t<m) : Wired m (threshold m r t) ∧
    ∀ x, Binary m x → base m r^(3*H m r)≤threshold m r t x ∧
      threshold m r t x<2*base m r^(3*H m r) ∧
      SizeGate.width (threshold m r t x)=pitch m r*(3*H m r)+1 := by
  apply outputs (ps:=kTail m r t) (N:=3*H m r) _ (fun _ h => k_tags h)
    (k_room m r ht) (pack_k m r t)
  have := height m r
  unfold Stable; omega

end WeightProjection
#print axioms WeightProjection.dim_output
#print axioms WeightProjection.k_output
