-- SPDX-License-Identifier: MIT
-- 将查询长度的尾计数转为精确有限和。u 为非负整数，所有除法向下取整。
import QueryDigits
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace QueryPacking
open SizeGate
variable {m b u z H A a s : Nat}

-- 每项对应一个输入。无需询问时最大有效边长记为 0。
structure Record where
  side : Nat
  budget : Nat
  longest : Nat

def Valid (a s : Nat) (r : Record) :=
  r.side=0 ∨ (r.side^a≤2^s*r.budget ∧
      width r.side+width r.budget+1≤r.longest)

def sumOver (f : Record → Nat) : List Record → Nat
  | [] => 0
  | r::rs => f r+sumOver f rs

def pop (z : Nat) : List Record → Nat :=
  sumOver (fun r => if r.side≤z then 1 else 0)
def loss (m b : Nat) (r : Record) := m-width b-width r.side
def debt (m b u : Nat) := sumOver (fun r => min (loss m b r) u)
def cutoff (m b u : Nat) := 2^(m-u)/b

theorem basic_length {r : Record} (valid : Valid a s r) :
    (a+1)*width r.side≤r.longest+(s+a+1) := by
  rcases valid with zero|⟨cap,fit⟩
  · rw [zero,show width 0=1 from rfl,Nat.mul_one]; omega
  by_cases zero : r.side=0
  · rw [zero,show width 0=1 from rfl,Nat.mul_one]; omega
  have pow := Nat.pow_le_pow_left (Nat.log2_self_le zero) a
  rw [← Nat.pow_mul,Nat.mul_comm _ a] at pow
  have big := Nat.mul_lt_mul_of_pos_left (in_width r.budget)
    (show 0<2^s from Nat.pow_pos (by decide))
  rw [← Nat.pow_add] at big
  have inc : a*r.side.log2<s+width r.budget := by
    apply Nat.lt_of_not_ge
    intro rev
    have high := Nat.pow_le_pow_right (by decide : 0<2) rev
    omega
  rw [Nat.succ_mul,width,Nat.mul_succ]
  unfold width at *
  omega

theorem pop_le (z : Nat) (rs : List Record) : pop z rs≤rs.length := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [pop,sumOver,List.length_cons] at ih ⊢
    split <;> omega

theorem counted (pos : 0<b) (r : Record) (low : u<loss m b r) :
    r.side≤cutoff m b u := by
  apply (Nat.le_div_iff_mul_le pos).mpr
  have first := Nat.mul_le_mul (Nat.le_of_lt (in_width r.side))
    (Nat.le_of_lt (in_width b))
  rw [← Nat.pow_add] at first
  apply Nat.le_trans first
  apply Nat.pow_le_pow_right (by decide)
  unfold loss at low; omega

theorem layer (pos : 0<b) (m u : Nat) (rs : List Record) :
    debt m b (u+1) rs≤debt m b u rs+pop (cutoff m b u) rs := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [debt,pop,sumOver] at ih ⊢
    by_cases low : u<loss m b r
    · rw [if_pos (counted pos r low),Nat.min_eq_right low,
        Nat.min_eq_right (Nat.le_of_lt low)]
      omega
    have le : loss m b r≤u := by omega
    rw [Nat.min_eq_left le,Nat.min_eq_left (Nat.le_succ_of_le le)]
    omega

end QueryPacking

namespace QueryPacking
open SizeGate
variable {m b u z H A a s K : Nat} {rs : List Record}

-- 每个整数层只要求出现一次有效的压缩轨迹及其像外性。
def Certified (m b H A : Nat) (rs : List Record) :=
  ∀ u, u<m → Bill m b (cutoff m b u) H A (pop (cutoff m b u) rs)

theorem count_layer (pos : 0<b) (full : rs.length=2^m) (bill : Certified m b H A rs)
    (early : u<m) :
    pop (cutoff m b u) rs ≤ (3*H+A+2+u)*2^(m-u) := by
  have le := pop_le (cutoff m b u) rs
  rw [full] at le
  have cost : cutoff m b u*b≤2^(m-u) := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
  exact Bill.tail pos le u (Nat.le_of_lt early) cost (bill u early)

-- 用剩余的几何级数作整数势函数，避免极限交换。
def rest (K m u : Nat) := 2*(K+u+1)*2^(m-u)

theorem shift (K : Nat) (early : u<m) :
    (K+u)*2^(m-u)+rest K m (u+1)=rest K m u := by
  unfold rest
  rw [show m-u=m-(u+1)+1 by omega,Nat.pow_succ]
  rw [← Nat.mul_assoc,← Nat.mul_assoc (2*(K+u+1))]
  rw [Nat.mul_right_comm (K+u),Nat.mul_right_comm (2*(K+u+1)),← Nat.add_mul]
  exact congrArg (fun x => x * 2^(m-(u+1))) (by omega)

theorem sum_debt (pos : 0<b) (full : rs.length=2^m) (bill : Certified m b H A rs) :
    debt m b m rs ≤ (2*(3*H+A+3))*2^m := by
  let K := 3*H+A+2
  have inv (u : Nat) (early : u≤m) : debt m b u rs+rest K m u≤rest K m 0 := by
    induction u with
    | zero =>
      have eq : debt m b 0 rs=0 := by
        clear bill full
        induction rs with
        | nil => rfl
        | cons r rs ih => simpa [debt,sumOver] using ih
      rw [eq,Nat.zero_add]
      exact Nat.le_refl _
    | succ u ih =>
      have le := ih (Nat.le_of_lt early)
      have next := layer pos m u rs
      have q : pop (cutoff m b u) rs≤(K+u)*2^(m-u) := count_layer pos full bill early
      have eq := shift K early
      omega
  exact Nat.le_trans (Nat.le_add_right _ _) (inv m (Nat.le_refl _))

theorem loss_comp (m b : Nat) (rs : List Record) :
    rs.length*m≤sumOver (fun r => width r.side) rs + debt m b m rs + rs.length*width b := by
  induction rs with
  | nil =>simp [sumOver,debt]
  | cons r rs ih =>
    simp only [List.length_cons,Nat.succ_mul,sumOver,debt] at ih ⊢
    rw [Nat.min_eq_left (show loss m b r≤m from Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))]
    unfold loss at *
    omega

theorem length_sum (valid : ∀ r, r∈rs → Valid a s r) :
    (a+1)*sumOver (fun r => width r.side) rs≤sumOver Record.longest rs+rs.length*(s+a+1) := by
  induction rs with
  | nil => simp [sumOver]
  | cons r rs ih =>
    have ht := ih (fun x mem => valid x (List.mem_cons_of_mem _ mem))
    have one := basic_length (valid r (List.mem_cons_self _ _))
    rw [sumOver,sumOver,List.length_cons,Nat.succ_mul rs.length,Nat.mul_add (a+1)]
    omega
end QueryPacking

namespace QueryPacking
open SizeGate
variable {m b H A a s : Nat} {rs : List Record}

def slack (H A a s : Nat) := s+a+1+(a+1)*(2*(3*H+A+3))

-- 目标式用总和与整数位数，不对平均值作近似。
theorem mean_length (pos : 0<b) (full : rs.length=2^m) (bill : Certified m b H A rs)
    (valid : ∀ r, r∈rs → Valid a s r) :
    (a+1)*m*2^m ≤ sumOver Record.longest rs + ((a+1)*width b+slack H A a s)*2^m := by
  have cap := sum_debt pos full bill
  have w := loss_comp m b rs
  have len := length_sum valid
  rw [full,Nat.mul_comm (2^m) m,Nat.mul_comm (2^m) (width b)] at w
  rw [full,Nat.mul_comm (2^m)] at len
  have r := Nat.mul_le_mul_left (a+1) w
  rw [←Nat.mul_assoc,Nat.mul_add (a+1),Nat.mul_add (a+1)] at r
  have d := Nat.mul_le_mul_left (a+1) cap
  rw [slack,Nat.add_mul ((a+1)*width b),Nat.add_mul (s+a+1),Nat.mul_assoc (a+1) (width b),
      Nat.mul_assoc (a+1) (2*(3*H+A+3))]
  omega

end QueryPacking
#print axioms QueryPacking.count_layer
#print axioms QueryPacking.sum_debt
#print axioms QueryPacking.mean_length
