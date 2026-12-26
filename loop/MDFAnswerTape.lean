-- SPDX-License-Identifier: MIT
-- 按低位在先的布尔链表切取二进制位，逐位计费。
import MDBudget
namespace MDBudget.Binary

def value : List Bool → Nat
  | [] => 0
  | b::xs => (if b then 1 else 0)+2*value xs

-- 存在性证明使用定长补零编码。实际读回答时不需要重新编码。
def bits : Nat → Nat → List Bool
  | 0,_ => []
  | k+1,n => decide (n%2=1)::bits k (n/2)

theorem bits_length (k n : Nat) : (bits k n).length=k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [bits,List.length_cons,ih]

theorem bits_value (k n : Nat) (h : n<2^k) : value (bits k n)=n := by
  induction k generalizing n with
  | zero =>
    rw [Nat.pow_zero] at h
    exact (show 0=n from by omega)
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [bits,value,ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr h)]
    simp only [decide_eq_true_eq]
    split <;> omega

def cut : Nat → List Bool → Bill (List Bool × List Bool)
  | 0,xs => .one ([],xs)
  | _+1,[] => .one ([],[])
  | k+1,b::xs =>
    let t := cut k xs
    ⟨(b::t.val.1,t.val.2),t.time+1⟩

theorem cut_time (k : Nat) (xs : List Bool) :
    (cut k xs).time≤k+1 ∧ (cut k xs).val.1.length≤k := by
  induction k generalizing xs with
  | zero => exact ⟨Nat.le_refl 1,Nat.le_refl 0⟩
  | succ k ih =>
    cases xs with
    | nil => simp [cut,Bill.one]
    | cons b xs => exact ⟨Nat.succ_le_succ (ih xs).1,Nat.succ_le_succ (ih xs).2⟩

theorem cut_sum (k : Nat) (xs : List Bool) :
    value (cut k xs).val.1<2^k ∧
    value xs=value (cut k xs).val.1+2^k*value (cut k xs).val.2 := by
  induction k generalizing xs with
  | zero => simp [cut,Bill.one,value]
  | succ k ih =>
    cases xs with
    | nil => exact ⟨Nat.pow_pos (by decide : 0<2),by simp [cut,Bill.one,value]⟩
    | cons b xs =>
      obtain ⟨a,h⟩ := ih xs
      dsimp only [cut,value]
      rw [Nat.pow_succ',Nat.mul_assoc]
      split <;> omega

theorem cut_ok (k : Nat) (xs : List Bool) :
    value (cut k xs).val.1=value xs % (2^k) ∧
    value (cut k xs).val.2=value xs / (2^k) := by
  obtain ⟨a,h⟩ := cut_sum k xs
  have t : 0<2^k := Nat.pow_pos (by decide)
  rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,Nat.add_mul_div_left _ _ t,
    Nat.div_eq_of_lt a,Nat.zero_add]
  exact ⟨rfl,rfl⟩

def block (i k : Nat) (xs : List Bool) : Bill (List Bool) :=
  let t := cut i xs
  let u := cut k t.val.2
  ⟨u.val.1,t.time+u.time+1⟩

theorem block_ok (i k : Nat) (xs : List Bool) :
    value (block i k xs).val=value xs / (2^i) % (2^k) ∧
    (block i k xs).time≤i+k+3 ∧ (block i k xs).val.length≤k := by
  obtain ⟨a,_⟩ := cut_time i xs
  obtain ⟨b,c⟩ := cut_time k (cut i xs).val.2
  dsimp only [block]
  rw [(cut_ok _ _).1,(cut_ok _ _).2]
  exact ⟨rfl,by omega,c⟩

#print axioms bits_value
#print axioms block_ok
end MDBudget.Binary
