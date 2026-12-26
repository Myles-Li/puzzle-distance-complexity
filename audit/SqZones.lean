-- SPDX-License-Identifier: MIT
-- 中间常数的一整段 Q 块与任意输入线均分离。
import SqPins
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace SquareProjection
open SharedLine CubeGap
open WeightProjection (Bits Binary Pin fixed wire scan fit driven privatePins atSlot packVal rack scan_append scan_rack mem_rack mem_pair val_bound blockAt bit bit_low block_bit Wired slot_signal pack_join pack_fixed )
variable {m r t i j k l d c z : Nat} {p : Pin} {ps : List Pin}

theorem mark_inj (hi : i<m) (hj : j<m) (eq : f m i=f m j) : i=j := by
  by_cases lt : i<j
  · have := mark_lt lt hj; omega
  by_cases gt : j<i
  · have := mark_lt gt hi; omega
  omega

theorem xp_range (hi : i<m) (r : Nat) :
    xp m r i<S m r ∧ E m r+13*G m < H m r+H m r+xp m r i ∧
    H m r+H m r+xp m r i≤E m r+14*G m := by
  have := height m r; have := sizeG m; have := mark_band hi
  unfold xp; omega

theorem xp_inj (hi : i<m) (hj : j<m) (eq : xp m r i=xp m r j) : i=j := by
  have := mark_small hi r; have := mark_small hj r
  unfold xp at eq
  exact mark_inj hi hj (by omega)

theorem gap_range (h : i<j) (hj : j<m) (r : Nat) :
    E m r+Q m<cp m r i j ∧ cp m r i j<E m r+G m := by
  have hi := Nat.lt_trans h hj
  have := spaced h m; have := mark_band hi; have := mark_band hj
  have := cp_eq hi r j
  omega

theorem gap_inj (h : i<j) (hj : j<m) (g : k<l) (hl : l<m)
    (eq : cp m r i j=cp m r k l) : i=k := by
  have := cp_eq (Nat.lt_trans h hj) r j
  have := cp_eq (Nat.lt_trans g hl) r l
  have w : f m j-f m i=f m l-f m k := by omega
  exact (gap_unique h hj g hl w).1

inductive Zone (m r i : Nat) : Nat → Prop
  | lo (hi : i<m) : Zone m r i (xp m r i)
  | hi (hi : i<m) : Zone m r i (H m r+H m r+xp m r i)
  | gap (j : Nat) (h : i<j) (hj : j<m) : Zone m r i (cp m r i j)

def Stable (m r z : Nat) :=
  (S m r≤z ∧ z≤E m r+Q m) ∨
  (E m r+4*G m≤z ∧ z≤E m r+6*G m) ∨ E m r+18*G m≤z

theorem Zone.small (w : Zone m r i z) : i<m := by
  cases w <;> omega

theorem Zone.regions (w : Zone m r i z) :
    z<S m r ∨ (E m r+Q m<z ∧ z<E m r+G m) ∨ (E m r+13*G m<z ∧ z≤E m r+14*G m) := by
  cases w with
  | lo hi => exact .inl (xp_range hi _).1
  | hi hi => exact .inr (.inr (xp_range hi _).2)
  | gap _ h hj => exact .inr (.inl (gap_range h hj _))

theorem Zone.off (w : Zone m r i z) (fixed : Stable m r z) : False := by
  have x := w.regions
  have := height m r; have := sizeG m
  have := bigG m
  unfold Stable at fixed
  omega

theorem Zone.unique {q : Nat} (u : Zone m r i z) (v : Zone m r k q) (eq : z=q) : i=k := by
  have := height m r; have := sizeG m
  cases u with
  | lo hi =>
    have := xp_range hi r
    cases v with
    | lo hk => exact xp_inj (r:=r) hi hk (by omega)
    | hi hk => have := xp_range hk r; omega
    | gap _ h hj => have := gap_range h hj r; omega
  | hi hi =>
    have := xp_range hi r
    cases v with
    | lo hk => have := xp_range hk r; omega
    | hi hk => exact xp_inj (r:=r) hi hk (by omega)
    | gap _ h hj => have := gap_range h hj r; omega
  | gap _ h hj =>
    have := gap_range h hj r
    cases v with
    | lo hk => have := xp_range hk r; omega
    | hi hk => have := xp_range hk r; omega
    | gap _ g hl => exact gap_inj h hj g hl eq

end SquareProjection
#print axioms SquareProjection.Zone.unique
