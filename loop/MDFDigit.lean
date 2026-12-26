-- SPDX-License-Identifier: MIT
-- 从一项幂和读出指定次数的重数。项数小于基数便没有进位。
import MDFBipartite
namespace MDFlow.Bip
variable {A : Type}

def powers (B : Nat) (d : A → Nat) : List A → Nat
  | [] => 0
  | x::xs => B^(d x)+powers B d xs

def level (d : A → Nat) (n : Nat) (xs : List A) := xs.filter (fun x => decide (d x=n))

theorem split_digit {B : Nat} (hb : 0<B) (d : A → Nat) (n : Nat) (xs : List A) :
    ∃ lo hi, powers B d xs=lo+B^n*((level d n xs).length+B*hi) ∧
      B*lo≤xs.length*B^n := by
  induction xs with
  | nil => exact ⟨0,0,by simp [powers,level]⟩
  | cons x xs ih =>
    obtain ⟨lo,hi,p,h⟩ := ih
    have count : level d n (x::xs)=
        if d x=n then x::level d n xs else level d n xs := by
      simp [level,List.filter_cons]
    rw [powers,p,count,List.length_cons,Nat.succ_mul]
    by_cases same : d x=n
    · rw [if_pos same,same,List.length_cons]
      refine ⟨lo,hi,?_,by omega⟩
      rw [show (level d n xs).length+1+B*hi=(level d n xs).length+B*hi+1 by omega,
          Nat.mul_add _ _ 1,Nat.mul_one]
      omega
    rw [if_neg same]
    by_cases lt : d x<n
    · have q : B*B^(d x)≤B^n := by
        rw [Nat.mul_comm,←Nat.pow_succ]
        exact Nat.pow_le_pow_right hb lt
      exact ⟨B^(d x)+lo,hi,by omega,by rw [Nat.mul_add];omega⟩
    let j := d x-n-1
    have q : B^(d x)=B^n*(B*B^j) := by
      rw [Nat.mul_comm B (B^j),←Nat.pow_succ,←Nat.pow_add]
      exact congrArg (fun u : Nat => B^u) (show d x=n+j.succ by omega)
    refine ⟨lo,B^j+hi,?_,by omega⟩
    rw [q,Nat.mul_add B (B^j),show (level d n xs).length+(B*B^j+B*hi)=
      B*B^j+((level d n xs).length+B*hi) by omega,
      Nat.mul_add (B^n) (B*B^j)]
    omega

theorem short_level (d : A → Nat) (n : Nat) (xs : List A) :
    (level d n xs).length≤xs.length := by
  unfold level
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter_cons,List.length_cons]
    split
    · rw [List.length_cons];omega
    omega

def digit (B n z : Nat) := z/(B^n)%B

theorem recover_digit (B : Nat) (d : A → Nat) (n : Nat) (xs : List A)
    (h : xs.length<B) : digit B n (powers B d xs)=(level d n xs).length := by
  have b : 0<B := by omega
  obtain ⟨lo,hi,e,f⟩ := split_digit b d n xs
  have t : 0<B^n := Nat.pow_pos b
  have l := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt f (Nat.mul_lt_mul_of_pos_right h t))
  have k := Nat.lt_of_le_of_lt (short_level d n xs) h
  rw [digit,e,Nat.add_mul_div_left _ _ t,Nat.div_eq_of_lt l,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k]

#print axioms recover_digit
end MDFlow.Bip
