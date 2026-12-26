-- SPDX-License-Identifier: MIT
-- 最高位严格有序时，每个系数都压过所有较小系数的绝对值总和。
import CutPair
set_option maxHeartbeats 1500000
namespace LiteralLength
variable {F G : Field} {i n q s t : Nat}

theorem full_mass (F : Field) (s n : Nat) : sum n (fun j => mass F j s)<2^s := by
  induction s with
  | zero => rw [show (fun j => mass F j 0)=(fun _ => 0) from rfl,zeros];decide
  | succ s ih =>
    have a := single (F s) n
    have b := Nat.mul_le_mul_left (2^s) a
    rw [Nat.mul_one] at b
    have defn (j : Nat) : mass F j (s+1)=mass F j s+2^s*useBit (F s) j := by
      rw [mass,Nat.mul_comm]
    simp only [defn]
    rw [sum_add,sum_mul,Nat.pow_succ]
    omega

theorem full_abs (F : Field) (s n : Nat) :
    sum n (fun j => (read F s j).natAbs)<2^s :=
  Nat.lt_of_le_of_lt (sum_le (fun i _ => bound F i s)) (full_mass F s n)

def size (F : Field) (s n : Nat) := sum n (fun j => (read F s j).natAbs)

theorem dominates (live : 0<leading F i s)
    (h : ∀ j, j<i → leading F j s<leading F i s) :
    size F s i<(read F s i).natAbs := by
  induction s with
  | zero => exact False.elim (Nat.not_lt_zero _ live)
  | succ s ih =>
    have off (j : Nat) (hj : j<i) : useBit (F s) j≠1 := by
      intro u
      have := leading_le F i (s+1)
      have p := h j hj
      rw [leading,if_pos u] at p
      omega
    have low : size F (s+1) i=size F s i := by
      apply sum_congr
      intro j hj
      unfold read
      rw [coeff,bit_off _ _ _ (off j hj),Int.add_zero]
    rw [low,read,coeff]
    by_cases on₁ : useBit (F s) i=1
    · have hi := bit_abs (F s) i s
      rw [on₁,Nat.one_mul] at hi
      have all := full_abs F s (i+1)
      rw [sum] at all
      unfold size
      unfold read at all ⊢
      omega
    rw [leading,if_neg on₁] at live
    rw [bit_off _ _ _ on₁,Int.add_zero]
    apply ih live
    intro j hj
    have p := h j hj
    rwa [leading,if_neg (off j hj),leading,if_neg on₁] at p

theorem Ordered.dom (ord : Ordered F s q) (hi : i<q) :
    size F s i<(read F s i).natAbs :=
  dominates (ord.1 i hi) (fun j hj => ord.2 j i hj hi)

end LiteralLength
#print axioms LiteralLength.Ordered.dom
