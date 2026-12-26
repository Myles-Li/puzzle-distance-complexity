-- SPDX-License-Identifier: MIT
-- 将逐位置容量和接线唯一性合成两个字段的固定长度投影。
import SqRoom
import SqRead
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace SquareProjection
open SharedLine CubeGap
open WeightProjection (Bits Binary Pin fixed wire scan fit driven privatePins atSlot packVal rack scan_append scan_rack mem_rack mem_pair val_bound blockAt bit bit_low block_bit Wired slot_signal pack_join pack_fixed )
variable {m r N t : Nat} {ps : List Pin} {x : Bits}

theorem outputs {v : Bits → Nat} (first : Stable m r N)
    (rest : ∀ p, p∈ps → tagged m r p ∧ p.place<N)
    (room : ∀ x, Binary m x → ∀ z, atSlot z x ps<base m r)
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
  · have big : ∀ x, Binary m x → ∀ z, atSlot z x (fixed N 1::ps)<base m r := by
      intro x hx z
      change (if N=z then 1 else 0)+atSlot z x ps<base m r
      by_cases e : N=z
      · have q : atSlot z x ps=0 := silent x (by
          intro p hp
          have := (rest p hp).2
          omega)
        rw [q,if_pos e,base_eq]
        decide
      rw [if_neg e,Nat.zero_add]
      exact room x hx z
    have tail := wire_bits ok w (pitch m r) (by unfold pitch;omega) big
    rw [show (fun x => packVal (2^pitch m r) x (fixed N 1::ps))=v from funext shape] at tail
    exact tail
  intro x hx
  have bound := pack_bound (room x hx) (N:=N) (fun p h => (rest _ h).2)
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
    (k_room m r t) (pack_k m r t ht)
  have := height m r
  unfold Stable; omega

end SquareProjection
#print axioms SquareProjection.dim_output
#print axioms SquareProjection.k_output

