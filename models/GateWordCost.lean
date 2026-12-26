-- SPDX-License-Identifier: MIT
-- 单步和解码槽数为程序实际累积的计数。表模型按每次单步至多全表一遍、
-- 末盘比较至多全表一遍计费。这里计记录、符号和格更新，不计图灵机位操作。
import GateWordVerify
namespace SizeGate.Word
open Threshold Mode
set_option maxHeartbeats 1000000

theorem tally (d : Kind) (t : Mode) (z : Tape) (u v : Bits) :
    let R := execute d t z u v
    R.slots≤2*quota d t z.length ∧ R.calls≤2*quota d t z.length := by
  dsimp only [execute]
  cases p : parse t z with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some a =>
    obtain ⟨n,k⟩ := a
    obtain ⟨h,_,le,_⟩ := input_size p
    have q : cap d n≤quota d t z.length := monotone d le
    have l := Nat.min_le_right k (cap d n)
    have bound : cap d n+min k (cap d n)≤2*quota d t z.length := by omega
    have e := (task d n h).test_cost (cap d n) (min k (cap d n)) u v
    simp only [dif_pos h]
    exact ⟨Nat.le_trans e.1 bound,Nat.le_trans e.2 bound⟩

-- 单次换位、行推、列推都可对每一格独立求新值。
-- 当前程序把这些更新合成函数，末盘每格的求值至多逐一经过这些更新。
def grid (d : Kind) (n : Nat) : Nat :=
  match d with
  | .slide => (SlideCore.Finishing.area n n).length
  | .loop => Rect.total n (fun _=>n)

@[simp] theorem grid_size (d : Kind) (n : Nat) : grid d n=n*n := by
  cases d
  · exact SlideCore.Finishing.alen _ _
  exact Rect.total_const _ _

def bill (d : Kind) (n : Nat) (r : Game.Report) :=
  block n*r.slots + r.calls + grid d n*(r.calls + if r.compared then 1 else 0)

def work (d : Kind) (t : Mode) (z : Tape) (u v : Bits) : Nat :=
  z.length+2 + match parse t z with
    | none => 0
    | some (n,_) => bill d n (execute d t z u v)

def costBound (d : Kind) (t : Mode) (m : Nat) : Nat :=
  let q := 2*quota d t m
  let N := ceiling t m
  m+2 + ((m+3)*q + q + N*N*(q+1))

-- 无须另假设 u、v 合法或在量词长度之内，超长输入在第一个超额位即可停止。
theorem paid (d : Kind) (t : Mode) (z : Tape) (u v : Bits) :
    work d t z u v≤costBound d t z.length := by
  unfold work costBound
  dsimp only
  apply Nat.add_le_add_left
  cases p : parse t z with
  | none => exact Nat.zero_le _
  | some a =>
    obtain ⟨n,k⟩ := a
    obtain ⟨_,_,le,b⟩ := input_size p
    obtain ⟨s,c⟩ := tally d t z u v
    simp only [bill,grid_size]
    refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul b s) c)
      (Nat.mul_le_mul (Nat.mul_le_mul le le) (Nat.add_le_add c ?_))
    split <;> omega

theorem unary_cost (d : Kind) (z : Tape) (u v : Bits) :
    let m := z.length
    let q := 2*cap d m
    work d unary z u v≤m+2+((m+3)*q+q+m*m*(q+1)) :=
  paid d unary z u v

-- m+3≤3·2^m。对二进制主带给共同的单指数上界。
theorem exp (m : Nat) : m<2^m := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; omega

theorem small_quota (d : Kind) (m : Nat) : quota d binary m≤2^(64+m*3) := by
  rw [Nat.pow_add,Nat.pow_mul]
  cases d with
  | slide => exact Nat.le_refl _
  | loop =>
    exact Nat.mul_le_mul (show 2^11≤2^64 by decide)
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide) : 0<2^m) (by decide : 2≤3))

theorem binary_lengths (d : Kind) (m : Nat) :
    lengthBound d binary m≤2^(66+m*4) := by
  have e := exp m
  have x : m+3≤2^(2+m) := by rw [Nat.pow_add]; omega
  have y := Nat.mul_le_mul x (small_quota d m)
  rw [←Nat.pow_add,show 2+m+(64+m*3)=66+m*4 by omega] at y
  exact y

theorem binary_cost (d : Kind) (z : Tape) (u v : Bits) :
    work d binary z u v≤2^(69+z.length*5) := by
  apply Nat.le_trans (paid d binary z u v)
  generalize z.length=m
  let N := 2^m
  let q := 2*quota d binary m
  let A := 2^(65+m*3)
  have a : m<N := exp m
  have b : q≤A := by
    have f := Nat.mul_le_mul_left 2 (small_quota d m)
    rw [←Nat.pow_succ', show (64+m*3).succ=65+m*3 by omega] at f
    exact f
  have c : 1≤A := Nat.pow_pos (by decide)
  have pos : 0<N := by omega
  have NQ : N≤N*N := Nat.le_mul_of_pos_right _ pos
  have B : N≤N*N*A := Nat.le_trans NQ (Nat.le_mul_of_pos_right _ c)
  have C : q≤N*N*A := Nat.le_trans b (Nat.le_mul_of_pos_left _ (Nat.mul_pos pos pos))
  have D := Nat.mul_le_mul (show m+3≤4*(N*N) by omega) b
  rw [Nat.mul_assoc 4] at D
  have E := Nat.mul_le_mul_left (N*N) (show q+1≤2*A by omega)
  rw [Nat.mul_left_comm _ 2] at E
  have bound : 2^(69+m*5)=16*(N*N*A) := by
    dsimp only [N,A]
    rw [←Nat.pow_add,←Nat.pow_add,show 16=2^4 by decide,←Nat.pow_add]
    congr 1
    omega
  rw [bound]
  change m+2+((m+3)*q+q+N*N*(q+1))≤16*(N*N*A)
  omega

#print axioms tally
#print axioms unary_cost
#print axioms binary_lengths
#print axioms binary_cost
end SizeGate.Word
