-- SPDX-License-Identifier: MIT
-- 每条输出线的实际读数。先按 B 进制块分解，再取块内二进制位。
import QWires
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
namespace WeightProjection
open SharedLine
variable {m r j i B : Nat} {p : Pin} {ps : List Pin} {x : Bits}

theorem split_block (hx : Binary m x) (ok : fit m ps) (pos : 0<B) (j : Nat) :
    ∃ l h, l≤mass ps*B^(j-1) ∧ (j=0 → l=0) ∧
      packVal B x ps=l+B^j*(atSlot j x ps+B*h) := by
  induction ps with
  | nil => exact ⟨0,0,by simp [mass,scan],fun _ => rfl,by simp [packVal,atSlot,scan]⟩
  | cons p ps ih =>
    obtain ⟨l,h,low,zero,eq⟩ := ih (fun t h => ok t (List.mem_cons_of_mem _ h))
    have val := val_bound hx (ok p (List.mem_cons_self _ _))
    have a : mass (p::ps)=p.scale+mass ps := rfl
    have b : packVal B x (p::ps)=Pin.val x p*B^p.place+packVal B x ps := rfl
    have c : atSlot j x (p::ps)=(if p.place=j then Pin.val x p else 0)+atSlot j x ps := rfl
    have lg : l≤mass (p::ps)*B^(j-1) :=
      Nat.le_trans low (Nat.mul_le_mul_right _ (by rw [a]; exact Nat.le_add_left _ _))
    by_cases lt : p.place<j
    · refine ⟨Pin.val x p*B^p.place+l,h,?_,by intro;omega,?_⟩
      · rw [a,Nat.add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul val (Nat.pow_le_pow_right pos (by omega))) low
      rw [b,c,if_neg (by omega),Nat.zero_add,eq,Nat.add_assoc]
    by_cases same : p.place=j
    · refine ⟨l,h,lg,zero,?_⟩
      rw [b,c,if_pos same,same,eq,Nat.mul_comm (Pin.val x p),Nat.add_assoc (Pin.val x p),
        Nat.mul_add (B^j) (Pin.val x p)]
      omega
    let d := p.place-(j+1)
    have lift : Pin.val x p*B^p.place=B^j*(B*(Pin.val x p*B^d)) := by
      have n : p.place=j+(1+d) := by dsimp only [d]; omega
      rw [n,Nat.pow_add,Nat.pow_add B 1,Nat.pow_one]
      simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    refine ⟨l,Pin.val x p*B^d+h,lg,zero,?_⟩
    rw [b,c,if_neg same,Nat.zero_add,lift,eq,Nat.mul_add B _ h,
      Nat.add_left_comm (atSlot j x ps),Nat.mul_add (B^j) (B*(Pin.val x p*B^d))]
    omega

def blockAt (B j n : Nat) := n/B^j%B

theorem read_slot (hx : Binary m x) (ok : fit m ps) (room : mass ps<B) (j : Nat) :
    blockAt B j (packVal B x ps)=atSlot j x ps := by
  have pos : 0<B := Nat.lt_of_le_of_lt (Nat.zero_le _) room
  obtain ⟨l,h,low,zero,eq⟩ := split_block hx ok pos j
  have lim : l<B^j := by
    cases j with
    | zero => rw [zero rfl]; exact Nat.zero_lt_one
    | succ j =>
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.lt_of_le_of_lt low (Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos pos))
  have cost := Nat.lt_of_le_of_lt (slot_bound hx ok j) room
  rw [blockAt,eq,Nat.add_mul_div_left _ _ (Nat.pow_pos pos),Nat.div_eq_of_lt lim,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt cost]

end WeightProjection
#print axioms WeightProjection.read_slot
