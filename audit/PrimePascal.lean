-- SPDX-License-Identifier: MIT
-- 为二次长度上界准备一个弱素数区间定理。先证帕斯卡递推的两条乘法恒等式。
set_option maxHeartbeats 1300000
namespace SmallPrime
variable {n a b k : Nat}

def bin : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => bin n (k+1)+bin n k

theorem pos (h : k≤n) : 0<bin n k := by
  induction n generalizing k with
  | zero => rw [show k=0 by omega,bin];decide
  | succ n ih =>
    cases k with
    | zero => rw [bin];decide
    | succ k =>
      have := ih (by omega : k≤n)
      rw [bin];omega

theorem upper (n k : Nat) : bin n k≤2^n := by
  induction n generalizing k with
  | zero => cases k <;>simp [bin]
  | succ n ih =>
    cases k with
    | zero => rw [bin];exact Nat.pow_pos (by decide)
    | succ k =>
      have u := ih k
      have v := ih (k+1)
      rw [bin,Nat.pow_succ];omega

theorem edge (n k : Nat) : (k+1)*bin (n+1) (k+1)=(n+1)*bin n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [bin]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp only [bin,Nat.one_mul,Nat.mul_one] at h ⊢
      omega
    | succ k =>
      have h := ih k
      have q := ih (k+1)
      rw [bin,Nat.mul_add,q,Nat.succ_mul (k+1),h,Nat.succ_mul (n+1),
        show bin (n+1) (k+1)=bin n (k+1)+bin n k from rfl,Nat.mul_add]
      omega

def H (a b : Nat) := (a+b+1)*bin (a+b) b

theorem forward (a b : Nat) : (b+1)*H a (b+1)=(a+b+2)*H a b := by
  rw [H,H,←Nat.add_assoc a b 1,Nat.mul_left_comm,edge]

theorem diagonal (a b : Nat) : (b+1)*H a (b+1)=(a+1)*H (a+1) b := by
  have p := edge (a+b+1) b
  rw [bin,Nat.mul_add,Nat.succ_mul (a+b+1),Nat.succ_mul b (bin (a+b+1) b)] at p
  have e : (b+1)*bin (a+b+1) (b+1)=(a+1)*bin (a+b+1) b := by
    rw [Nat.add_mul (a+b) 1,Nat.add_mul a b,Nat.one_mul] at p
    rw [Nat.succ_mul a]
    omega
  rw [H,H,show a+1+b=a+b+1 by omega,←Nat.add_assoc a b 1,Nat.mul_left_comm,
    e,Nat.mul_left_comm (a+1)]
end SmallPrime
#print axioms SmallPrime.diagonal
