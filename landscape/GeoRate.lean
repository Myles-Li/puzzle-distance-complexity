/-
SPDX-License-Identifier: MIT
显式输入位数下界。由 (i+1)(q−i)≥q 逐项配对，
得 (q!)²≥q^q。适用于 n≥512，无整除条件。
-/
import GeoPerm
namespace Geo
set_option maxHeartbeats 1100000
variable {n q m w : Nat}

-- 配对取前 m 项。尾部 (q-m)! 保持等式归纳，不使用除法。
theorem paired_product (bound : m≤q) :
    q^m * Belt.fact (q-m) ≤ Belt.fact m * Belt.fact q := by
  induction m with
  | zero => simp [Belt.fact]
  | succ m ih =>
    have slot : q≤(m+1)*(q-m) := by
      have above := Nat.le_mul_of_pos_right m (show 0<q-m by omega)
      rw [Nat.succ_mul]
      omega
    have prev := ih (by omega)
    have extra : (q-m)*Belt.fact (q-(m+1))=Belt.fact (q-m) := by
      have eq : q-m=q-(m+1)+1 := by omega
      rw [eq,Belt.fact]
    calc
      q^(m+1)*Belt.fact (q-(m+1))
          = q * (q^m * Belt.fact (q-(m+1))) := by
            rw [Nat.pow_succ,Nat.mul_comm (q^m),Nat.mul_assoc]
      _ ≤ (m+1)*(q-m)*(q^m*Belt.fact (q-(m+1))) := Nat.mul_le_mul_right _ slot
      _ = (m+1)*(q^m * Belt.fact (q-m)) := by
        rw [Nat.mul_assoc,Nat.mul_left_comm (q-m),extra]
      _ ≤ (m+1)*(Belt.fact m * Belt.fact q) := Nat.mul_le_mul_left _ prev
      _ = Belt.fact (m+1)*Belt.fact q := by rw [Belt.fact,Nat.mul_assoc]

theorem square_fact (q : Nat) : q^q ≤ Belt.fact q ^ 2 := by
  have bound := paired_product (Nat.le_refl q)
  rw [Nat.sub_self,Belt.fact,Nat.mul_one] at bound
  rw [Nat.pow_succ,Nat.pow_one]
  exact bound

def rate := 21*2*(384*384)

theorem word_bound (two : 2≤q) (near : n≤384*q) (wide : 2^w≤2*(n*n)) :
    2^w ≤ q^21 := by
  have cap : n≤q^10 := by
    rw [Nat.pow_succ]
    exact Nat.le_trans near (Nat.mul_le_mul_right _
      (Nat.le_trans (show 384≤2^9 by decide) (Nat.pow_le_pow_left two _)))
  have sq := Nat.mul_le_mul cap cap
  rw [←Nat.pow_add] at sq
  rw [Nat.pow_succ]
  exact Nat.le_trans wide (by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul sq two)

theorem growth (two : 2≤q) (near : n≤384*q) (wide : 2^w≤2*(n*n)) :
    2^(w*(n*n)) ≤ (multiplicity q)^rate := by
  have sq := Nat.mul_le_mul near near
  rw [Nat.mul_mul_mul_comm] at sq
  calc
    2^(w*(n*n)) = (2^w)^(n*n) := Nat.pow_mul _ _ _
    _ ≤ (q^21)^(n*n) := Nat.pow_le_pow_left (word_bound two near wide) _
    _ = q^(21*(n*n)) := (Nat.pow_mul _ _ _).symm
    _ ≤ q^(21*((384*384)*(q*q))) := Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_left 21 sq)
    _ = ((q^q)^q)^(21*(384*384)) := by
      rw [←Nat.mul_assoc,Nat.mul_comm (21*(384*384)),Nat.pow_mul q (q*q),Nat.pow_mul q q q]
    _ ≤ ((Belt.fact q ^ 2)^q)^(21*(384*384)) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (square_fact _) _) _
    _ = (multiplicity q)^rate := by
      unfold multiplicity rate
      rw [←Nat.pow_mul (Belt.fact q) 2 q, Nat.mul_comm 2 q, Nat.pow_mul (Belt.fact q) q 2,
        ←Nat.pow_mul (Belt.fact q ^ q) 2, ←Nat.mul_assoc, Nat.mul_comm 2 21]


def width (n : Nat) := (n*n-1).log2+1
def inputBits (n : Nat) := width n*(n*n)

theorem width_exact (two : 2≤n) : n*n≤2^(width n) ∧ 2^(width n-1)<n*n := by
  have big := Nat.le_mul_of_pos_right n (show 0<n by omega)
  have nz : n*n-1≠0 := by omega
  have a : n*n-1 < 2^(width n) := (Nat.log2_lt nz).mp (Nat.lt_succ_self _)
  have b : 2^(n*n-1).log2 ≤ n*n-1 := by
    apply Nat.le_of_not_lt
    intro h
    exact Nat.lt_irrefl _ ((Nat.log2_lt nz).mpr h)
  have eq : width n-1=(n*n-1).log2 := by simp [width]
  rw [eq]
  omega

theorem width_bound (two : 2≤n) : 2^(width n) ≤ 2*(n*n) := by
  have high := (width_exact two).2
  rw [width,Nat.add_sub_cancel] at high
  rw [width,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.le_of_lt high)

theorem bit_growth (big : 512≤n) : 2^(inputBits n) ≤ (multiplicity (n/256))^rate :=
  growth (by omega) (by omega) (width_bound (by omega))

theorem rate_number : rate = 6193152 := by decide
#print axioms square_fact
#print axioms growth
#print axioms bit_growth
end Geo
