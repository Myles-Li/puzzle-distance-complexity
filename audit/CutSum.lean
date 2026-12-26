-- SPDX-License-Identifier: MIT
-- 仅用 Init 的有限求和。投影指的是每个输出位接到常量、输入位或其取反。
set_option maxHeartbeats 700000
namespace LiteralLength
variable {f g : Nat → Nat} {m n : Nat}

def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sum n f + f n

theorem sum_congr (p : ∀ i, i<n → f i=g i) : sum n f=sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,sum,ih (fun i hi => p i (by omega)),p n (by omega)]

theorem sum_le (p : ∀ i, i<n → f i≤g i) : sum n f≤sum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => exact Nat.add_le_add (ih (fun i hi => p i (by omega))) (p n (by omega))

theorem zeros (n : Nat) : sum n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem const (n a : Nat) : sum n (fun _ => a)=n*a := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,Nat.succ_mul]

theorem sum_add (n : Nat) (f g : Nat → Nat) :
    sum n (fun i => f i+g i)=sum n f+sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,ih,sum,sum];omega

theorem sum_mul (n a : Nat) (f : Nat → Nat) :
    sum n (fun i => a*f i)=a*sum n f := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,sum,Nat.mul_add]

theorem sum_comm (n m : Nat) (f : Nat → Nat → Nat) :
    sum n (fun i => sum m (f i))=sum m (fun j => sum n (fun i => f i j)) := by
  induction n with
  | zero => exact (zeros m).symm
  | succ n ih =>
    rw [sum,ih,←sum_add]
    rfl

theorem lone (m j : Nat) : sum m (fun i => if j=i then 1 else 0)=if j<m then 1 else 0 := by
  induction m with
  | zero => rw [sum,if_neg (Nat.not_lt_zero _)]
  | succ m ih =>
    rw [sum,ih]
    by_cases h : j=m
    · subst j; simp
    by_cases u : j<m
    · simp [u,h,show j<m+1 by omega]
    simp [u,h,show ¬j<m+1 by omega]

theorem geometric (n : Nat) : sum n (fun i => 2^i)+1=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum,Nat.pow_succ];omega

theorem scale (e d m : Nat) :
    sum m (fun f => if e+f<d then 2^(e+f) else 0)≤2^d := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [sum]
    by_cases u : e+m<d
    · rw [if_pos u]
      have p : sum m (fun f => if e+f<d then 2^(e+f) else 0)=
          2^e * sum m (fun i => 2^i) := by
        rw [←sum_mul]
        exact sum_congr (fun i hi => by rw [if_pos (by omega),Nat.pow_add])
      rw [p]
      have a := congrArg (fun x => 2^e*x) (geometric m)
      dsimp only at a
      rw [Nat.mul_add,Nat.mul_one,←Nat.pow_add] at a
      have b := Nat.pow_le_pow_right (show 0<2 by decide) (show e+m+1≤d by omega)
      rw [Nat.pow_succ] at b
      have c : 2^e * sum m (fun i => 2^i)≤2^(e+m) := by rw [←a]; exact Nat.le_add_right _ _
      exact Nat.le_trans (Nat.add_le_add_right c _) (by omega)
    rw [if_neg u,Nat.add_zero];exact ih

theorem triangle (n : Nat) :
    (n-5)*(n-4)=2*sum n (fun i => i-4) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum]
    by_cases h : n<5
    · rw [show n-5=0 by omega,Nat.zero_mul] at ih
      rw [show n+1-5=0 by omega,Nat.zero_mul]
      omega
    rw [show n+1-5=n-4 by omega,show n+1-4=n-5+2 by omega,
        Nat.mul_add,Nat.mul_comm (n-4) (n-5),ih]
    omega

end LiteralLength
