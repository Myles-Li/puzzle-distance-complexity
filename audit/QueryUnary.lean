-- SPDX-License-Identifier: MIT
-- 从尾计数得到常数分位数和排除多项式边长的整数版本。
import QueryMean
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace QueryPacking
variable {m b H A a z : Nat} {rs : List Record}

def guardBits (H A : Nat) := 3*H+A+2+4

theorem margin (K : Nat) : 2*(K+(K+4)) < 2^(K+4) := by
  induction K with
  | zero => decide
  | succ K ih =>
    rw [show K.succ+4=K+4+1 by omega,Nat.pow_succ 2 (K+4)]
    omega

-- 超过一半输入必须访问大于 2^(m-u)/b 的活跃尺寸。
theorem majority_large (pos : 0<b) (full : rs.length=2^m) (bill : Certified m b H A rs)
    (late : guardBits H A<m) :
    2*pop (cutoff m b (guardBits H A)) rs < rs.length := by
  let u := guardBits H A
  have c := Nat.mul_le_mul_left 2 (count_layer pos full bill late)
  have d := Nat.mul_lt_mul_of_pos_right (margin (3*H+A+2))
    (show 0<2^(m-u) from Nat.pow_pos (by decide))
  change 2*(3*H+A+2+u)*2^(m-u)<2^u*2^(m-u) at d
  rw [← Nat.pow_add,show u+(m-u)=m from Nat.add_sub_of_le (Nat.le_of_lt late)] at d
  rw [← Nat.mul_assoc 2] at c
  rw [full]
  exact Nat.lt_of_le_of_lt c d

theorem pop_full (all : ∀ r, r∈rs → r.side≤z) : pop z rs=rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have small := all r (List.mem_cons_self _ _)
    have tail := ih (fun x mem => all x (List.mem_cons_of_mem _ mem))
    simp only [pop,sumOver,if_pos small,List.length_cons] at tail ⊢
    omega

theorem expensive (pos : 0<b) (full : rs.length=2^m)
    (bill : Certified m b H A rs) (late : guardBits H A<m)
    (all : ∀ r, r∈rs → r.side≤z) : 2^(m-guardBits H A)<z*b := by
  have big := majority_large pos full bill late
  apply Nat.lt_of_not_ge
  intro low
  have maxSide : z≤cutoff m b (guardBits H A) := (Nat.le_div_iff_mul_le pos).mpr low
  have allSmall := pop_full (rs:=rs) (fun r h => Nat.le_trans (all r h) maxSide)
  rw [allSmall] at big
  omega

end QueryPacking
#print axioms QueryPacking.majority_large
#print axioms QueryPacking.expensive

namespace QueryPacking

-- 只须找到任意大的反例长度。取 m=2^(j+j)，避免对一般实数指数取整。
theorem outgrow (K c d m0 : Nat) :
    ∃ m : Nat, m0<m ∧ K<m ∧ 2^c*m^d*m≤2^(m-K) := by
  let j := 2*(d+1)+K+c+m0+1
  let m := 2^(j+j)
  have pos : 0<j := by omega
  have large : j+j<m := nat_gap _
  have square : j*j≤m := by
    have y := Nat.le_of_lt (nat_gap j)
    dsimp only [m]
    rw [Nat.pow_add]
    exact Nat.mul_le_mul y y
  have le : 2*(d+1)+(K+c)≤j := by omega
  have z := Nat.mul_le_mul_left j le
  rw [Nat.mul_add,Nat.mul_comm 2 (d+1),← Nat.mul_assoc,Nat.mul_comm _ 2] at z
  have w : K+c≤j*(K+c) := Nat.le_mul_of_pos_left _ pos
  refine ⟨m,by omega,by omega,?_⟩
  have e : c+(j+j)*d+(j+j)≤m-K := by
    rw [Nat.add_mul]
    rw [Nat.mul_succ] at z
    omega
  have bound := Nat.pow_le_pow_right (by decide : 0<2) e
  rw [Nat.pow_add,Nat.pow_add, Nat.pow_mul] at bound
  exact bound

theorem exclude_poly (H A c d m0 : Nat) :
    ¬∀ m : Nat, m0<m → ∃ (b : Nat) (rs : List Record), 0<b ∧ b≤m ∧
      rs.length=2^m ∧ Certified m b H A rs ∧ ∀ r, r∈rs → r.side≤2^c*m^d := by
  intro bad
  obtain ⟨m,large,late,tiny⟩ := outgrow (guardBits H A) c d m0
  obtain ⟨b,rs,pos,small,full,bill,all⟩ := bad m large
  have high := expensive pos full bill late all
  exact Nat.not_le_of_lt high (Nat.le_trans (Nat.mul_le_mul_left _ small) tiny)

end QueryPacking
#print axioms QueryPacking.outgrow
#print axioms QueryPacking.exclude_poly
