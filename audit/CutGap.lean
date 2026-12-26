-- SPDX-License-Identifier: MIT
-- 在数值误差界下，用整数幂把 n^(2+1/r) 的承诺转为逐个查询的三次替代。
import CutFinal
set_option maxHeartbeats 1600000
namespace LiteralLength
variable {s t m r n u v : Nat}

theorem log_room (t : Nat) (large : 24≤t) : 4161*((t+1)*(t+1))<2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases k : t=23
    · subst t;decide
    have h := ih (by omega)
    have mass := Nat.mul_le_mul_right t (show 24≤t by omega)
    rw [Nat.pow_succ]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at h ⊢
    omega

theorem logarithm (pos : 0<r) (large : r*(r+24)+1≤s) (head : 2^(s-1)≤n) :
    (4161*s)^r < n := by
  let t := (s-1)/r
  have lower : r+24≤t := (Nat.le_div_iff_mul_le pos).2
    (by rw [Nat.mul_comm];omega)
  have upper : s≤(t+1)*r := by
    have h := Nat.mod_add_div (s-1) r
    have p := Nat.mod_lt (s-1) pos
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm t r]
    dsimp only [t];omega
  have size := Nat.le_trans upper
    (Nat.mul_le_mul_left (t+1) (by omega : r≤t+1))
  have small : 4161*s<2^t :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ size) (log_room t (by omega))
  have rise : (4161*s)^r<(2^t)^r := by
    generalize r=k at pos ⊢
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ,Nat.pow_succ]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt small) k))
        (Nat.mul_lt_mul_of_pos_left small (Nat.pow_pos (Nat.pow_pos (by decide))))
  rw [←Nat.pow_mul] at rise
  exact Nat.lt_of_lt_of_le rise (Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)) head)

theorem high_power (pos : 0<r) (large : r*(r+24)+1≤s)
    (head : 2^(s-1)≤n) (err : u≤4161*n^2*s)
    (gap : n^(2*r+1)≤v^r) : u<v := by
  have h := logarithm pos large head
  have npos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide) (n:=s-1)) head
  have gain := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos npos (n:=2*r))
  rw [←Nat.pow_succ, Nat.pow_mul, ←Nat.mul_pow,
    ←Nat.mul_assoc,Nat.mul_comm (n^2) 4161] at gain
  by_cases small : u<v
  · exact small
  have e := Nat.pow_le_pow_left (by omega : v≤4161*n^2*s) r
  exact False.elim ((Nat.not_lt_of_le (Nat.le_trans gap e)) gain)

end LiteralLength
#print axioms LiteralLength.high_power
namespace LiteralLength
variable {m t r : Nat} {A B : Digits} {D : Int → Int} {neg : Bool}

def Envelope (D : Int → Int) :=
  ∀ n : Int, ∀ s : Nat, 256≤n.natAbs → 0≤n →
    2^(s-1)≤n.natAbs → n.natAbs<2^s →
    (D n-n^3).natAbs≤4161*n.natAbs^2*s

def Canonical (A : Digits) (m : Nat) :=
  ∀ k w, Group 0 m k w → 2^(A.len-1)≤(A.out w).natAbs ∧ (A.out w).natAbs<2^A.len

def Margin (A B : Digits) (D : Int → Int) (m r : Nat) :=
  ∀ k w, Group 0 m k w →
    (A.out w).natAbs^(2*r+1)≤(D (A.out w)-B.out w).natAbs^r

theorem Computes.width (p : Computes A B D neg m t) (pos : 1≤t) (room : t+2≤m) :
    m≤A.len+2 := by
  let X := program A B D neg m
  obtain ⟨f,h⟩ := sorting X.F X.s X.m
  have c := p.cross.rename h
  rw [show t=t-1+1 by omega] at c
  have w : m≤activeCount A.line A.len m+2 :=
    (Query.arranged h).few c (by change t-1+3≤m;omega)
  have := active_s A.line A.len m
  omega
theorem gap_length (bound : Envelope D) (p : Computes A B D neg m t)
    (canonical : Canonical A m) (gap : Margin A B D m r)
    (pos : 0<r) (large : r*(r+24)+3≤m) (big : 32≤m) (left : 2*t≤m) (right : m≤2*t+2) :
    m*m≤1024*(A.len+B.len) := by
  have s := p.width (by omega) (by omega)
  apply cubic_length p big left right
  intro k w ok
  obtain ⟨lead,fit⟩ := canonical k w ok
  have great : 256≤(A.out w).natAbs :=
    Nat.le_trans (show 256≤2^8 by decide) (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (by omega : 8≤A.len-1)) lead)
  exact high_power pos (by omega : r*(r+24)+1≤A.len) lead
    (bound _ _ great (A.nonnegative w) lead fit) (gap _ _ ok)
end LiteralLength
#print axioms LiteralLength.Computes.width
#print axioms LiteralLength.gap_length
