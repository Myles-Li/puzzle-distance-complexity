-- SPDX-License-Identifier: MIT
-- 逐位读取只要求每个块局部无进位。允许整张清单的总系数任意大。
import SqBlock
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace SquareProjection
open SharedLine CubeGap
open WeightProjection (Bits Binary Pin fixed wire scan fit driven privatePins atSlot packVal rack scan_append scan_rack mem_rack mem_pair val_bound blockAt bit bit_low block_bit Wired slot_signal pack_join pack_fixed )

variable {m r j N B : Nat} {p : Pin} {ps : List Pin} {x : Bits}

def below (B j : Nat) (x : Bits) :=
  scan (fun p => if p.place<j then Pin.val x p*B^p.place else 0)

theorem below_next (B j : Nat) (x : Bits) (ps : List Pin) :
    below B (j+1) x ps = below B j x ps + B^j*atSlot j x ps := by
  induction ps with
  | nil => simp [below,atSlot,scan]
  | cons p ps ih =>
    simp only [below,scan,atSlot,Nat.mul_add] at ih ⊢
    rw [ih]
    by_cases h : p.place<j
    · rw [if_pos (show p.place<j+1 by omega),if_pos h,if_neg (show p.place≠j by omega),
        Nat.mul_zero];omega
    by_cases eq : p.place=j
    · rw [if_pos (show p.place<j+1 by omega),if_neg h,if_pos eq,eq,
        Nat.mul_comm (Pin.val x p)];omega
    rw [if_neg (show ¬p.place<j+1 by omega),if_neg h,if_neg eq,Nat.mul_zero];omega

theorem below_small (room : ∀ z, atSlot z x ps<B) (j : Nat) : below B j x ps<B^j := by
  induction j with
  | zero =>
    have zero : below B 0 x ps=0 := by
      clear room
      induction ps with
      | nil => rfl
      | cons p ps ih => simpa [below,scan,Nat.not_lt_zero] using ih
    rw [zero,Nat.pow_zero];decide
  | succ j ih =>
    have h := Nat.mul_le_mul_left (B^j) (room j)
    rw [Nat.mul_succ] at h
    rw [below_next,Nat.pow_succ];omega

theorem split_upper (B j : Nat) (x : Bits) (ps : List Pin) :
    ∃ h, packVal B x ps=below B j x ps+B^j*h := by
  induction ps with
  | nil => exact ⟨0,by simp [packVal,below,scan]⟩
  | cons p ps ih =>
    obtain ⟨h,eq⟩ := ih
    have pv : packVal B x (p::ps)=Pin.val x p*B^p.place+packVal B x ps := rfl
    have bv : below B j x (p::ps)=(if p.place<j then Pin.val x p*B^p.place else 0)+below B j x ps := rfl
    by_cases lt : p.place<j
    · exact ⟨h,by rw [pv,bv,if_pos lt,eq,Nat.add_assoc]⟩
    let d := p.place-j
    have lift : Pin.val x p*B^p.place=B^j*(Pin.val x p*B^d) := by
      conv => lhs; rhs; rw [show p.place=j+d by dsimp only [d];omega]
      rw [Nat.pow_add,Nat.mul_left_comm]
    refine ⟨Pin.val x p*B^d+h,?_⟩
    rw [pv,bv,if_neg lt,lift,eq,Nat.mul_add]
    omega

theorem read_slot (room : ∀ z, atSlot z x ps<B) (j : Nat) :
    blockAt B j (packVal B x ps)=atSlot j x ps := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) (room 0)
  obtain ⟨h,eq⟩ := split_upper B (j+1) x ps
  rw [below_next,Nat.pow_succ,Nat.mul_assoc,Nat.add_assoc,←Nat.mul_add] at eq
  rw [blockAt,eq,Nat.add_mul_div_left _ _ (Nat.pow_pos pos),
    Nat.div_eq_of_lt (below_small room j),Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (room j)]

theorem pack_bound (room : ∀ z, atSlot z x ps<B)
    (top : ∀ p, p∈ps → p.place<N) : packVal B x ps<B^N := by
  have eq : packVal B x ps=below B N x ps := by
    clear room
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have tail := ih (fun q mem => top q (List.mem_cons_of_mem _ mem))
      simp only [packVal,below,scan] at tail ⊢
      rw [tail,if_pos (top p (List.mem_cons_self _ _))]
  rw [eq]; exact below_small room _

theorem wire_bits (ok : fit m ps) (unique : privatePins ps) (k : Nat) (pos : 0<k)
    (room : ∀ x, Binary m x → ∀ j, atSlot j x ps<2^k) : Wired m (fun x => packVal (2^k) x ps) := by
  intro j
  let D := scan (fun p => if p.place=j/k then p.scale else 0) ps
  rcases slot_signal ok unique (j/k) with constant|⟨i,hi,sig⟩
  · refine .inl ⟨bit D (j%k),bit_low _ _,?_⟩
    intro x hx
    rw [block_bit _ _ k pos,read_slot (room x hx),constant x hx]
  by_cases off : bit D (j%k)=0
  · refine .inl ⟨0,by decide,?_⟩
    intro x hx
    rw [block_bit _ _ k pos,read_slot (room x hx),sig x hx]
    change bit (D*x i) (j%k)=0
    have v := hx i hi
    rcases (show x i=0 ∨ x i=1 by omega) with h|h
    · simp [h,bit]
    simpa [h] using off
  refine .inr ⟨i,hi,?_⟩
  intro x hx
  rw [block_bit _ _ k pos,read_slot (room x hx),sig x hx]
  change bit (D*x i) (j%k)=x i
  have v := hx i hi
  rcases (show x i=0 ∨ x i=1 by omega) with h|h
  · simp [h,bit]
  rw [h,Nat.mul_one]
  have := bit_low D (j%k); omega

end SquareProjection
#print axioms SquareProjection.wire_bits
