-- SPDX-License-Identifier: MIT
-- 把中间常数 6t+3 分散到 Q 个八位块，保证每个块独立取值。
import SqDigits
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace SquareProjection
open SharedLine CubeGap
open WeightProjection (Bits Binary Pin fixed wire scan fit driven privatePins atSlot packVal rack scan_append scan_rack mem_rack mem_pair val_bound blockAt bit bit_low block_bit Wired slot_signal pack_join pack_fixed )

variable {p : Pin} {ps : List Pin} {n d v m r t z : Nat}

def blockPins : Nat → Nat → Nat → List Pin
  | 0,_,_ => []
  | n+1,d,v => fixed d (v%256)::blockPins n (d+1) (v/256)

theorem block_mem (mem : p∈blockPins n d v) :
    p.src=none ∧ d≤p.place ∧ p.place<d+n := by
  induction n generalizing d v with
  | zero => simp [blockPins] at mem
  | succ n ih =>
    rw [blockPins,List.mem_cons] at mem
    rcases mem with rfl|later
    · exact ⟨rfl,Nat.le_refl _,by simp only [fixed];omega⟩
    have := ih later
    exact ⟨this.1, by omega, by omega⟩

theorem silent (x : Bits) (off : ∀ p, p∈ps → p.place≠z) :
    atSlot z x ps=0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := ih (fun q mem => off q (List.mem_cons_of_mem p mem))
    change (if p.place=z then Pin.val x p else 0)+atSlot z x ps=0
    rw [if_neg (off p (List.mem_cons_self _ _)),h]

theorem block_bound (n d v z : Nat) (x : Bits) :
    atSlot z x (blockPins n d v) < 256 := by
  induction n generalizing d v with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    change (if d=z then v%256 else 0)+atSlot z x (blockPins n (d+1) (v/256)) < 256
    by_cases eq : d=z
    · rw [if_pos eq,silent (z:=z) x (ps:=blockPins n (d+1) (v/256)) (by
        intro p mem
        have := block_mem mem
        omega),Nat.add_zero]
      exact Nat.mod_lt _ (by decide)
    rw [if_neg eq,Nat.zero_add]; exact ih _ _

theorem block_pack (x : Bits) (small : v<256^n) :
    packVal 256 x (blockPins n d v) = v * 256^d := by
  induction n generalizing d v with
  | zero =>
    have h : v=0 := by rw [Nat.pow_zero] at small;omega
    simp [h,packVal,blockPins,scan]
  | succ n ih =>
    rw [Nat.pow_succ] at small
    have low : v/256<256^n := (Nat.div_lt_iff_lt_mul (by decide : 0<256)).mpr small
    rw [blockPins,pack_fixed,ih (d:=d+1) low,Nat.pow_succ]
    have eq := congrArg (fun k => k*256^d) (Nat.mod_add_div v 256)
    simpa only [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using eq

theorem center_pack (x : Bits) (ht : t<m) :
    packVal (base m r) x (blockPins (Q m) (E m r) (6*t+3))=(6*t+3)*base m r^E m r := by
  have u := big_poly m r
  rw [base_eq] at u ⊢
  have h := Nat.zero_le (m*m)
  have h3 := Nat.zero_le (m*m*m)
  exact block_pack x (by omega)
end SquareProjection
#print axioms SquareProjection.center_pack
#print axioms SquareProjection.block_bound
