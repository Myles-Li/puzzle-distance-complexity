-- SPDX-License-Identifier: MIT
-- 从二进制数值的逐位条件，落到真实规范编码的每个字符。加上唯一分隔符。
import QWeightProof
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
namespace WeightProjection
open SizeGate (Char3 Tape value bits width)
variable {m L N : Nat} {x : Bits} {v : Bits → Nat}

theorem raw_get (bs : List Bool) (j : Nat) (hj : j<bs.length) :
    bs.get? j=some (decide (bit (value bs) (bs.length-1-j)=1)) := by
  induction bs generalizing j with
  | nil => exact False.elim (Nat.not_lt_zero _ hj)
  | cons b bs ih =>
    have fit := SizeGate.fits bs
    cases j with
    | zero =>
      rw [List.length_cons,Nat.succ_eq_add_one bs.length,Nat.add_sub_cancel,Nat.sub_zero]
      cases b with
      | false =>
        simp [value,bit,Nat.div_eq_of_lt fit]
      | true =>
        have e : 2^bs.length+value bs=value bs+2^bs.length*1 := by omega
        have pos : 0<2^bs.length := Nat.pow_pos (by decide)
        have one : (2^bs.length+value bs)/2^bs.length=1 := by
          rw [e,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt fit]
        simp [value,bit,one]
    | succ j =>
      rw [List.length_cons] at hj
      have lt := Nat.lt_of_succ_lt_succ hj
      rw [List.get?_cons_succ,ih _ lt,List.length_cons,Nat.succ_eq_add_one bs.length,Nat.add_sub_cancel]
      rw [show bs.length-1-j=bs.length-(j+1) by omega]
      cases b with
      | false => rfl
      | true =>
        have d : bs.length-(j+1)<bs.length := by omega
        have v : value (true::bs)=2^bs.length+value bs := by simp [value]
        rw [v,bit_divisor (2^bs.length+value bs) _ _ d,Nat.add_mod_left,Nat.mod_eq_of_lt fit]

theorem out_get (n j : Nat) (hj : j<width n) :
    ((bits n).map Char3.bit).get? j=some (.bit (decide (bit n (width n-1-j)=1))) := by
  rw [List.get?_map,raw_get _ _ (by simpa using hj),SizeGate.bits_ok,SizeGate.bits_len]
  rfl

def Terminal (m : Nat) (c : Bits → Option Char3) :=
  (∃ z, ∀ x, Binary m x → c x=some z) ∨
  ∃ i, i<m ∧ ∀ x, Binary m x → c x=some (.bit (decide (x i=1)))

theorem terminal_of_wire (h : Wired m v) (span : ∀ x, Binary m x → width (v x)=L)
    (j : Nat) (hj : j<L) :
    Terminal m (fun x => ((bits (v x)).map Char3.bit).get? j) := by
  rcases h (L-1-j) with ⟨c,_,q⟩|⟨i,hi,q⟩
  · refine .inl ⟨.bit (decide (c=1)),?_⟩
    intro x hx
    dsimp only; rw [out_get (v x) j (by rwa [span x hx]),span x hx,q x hx]
  refine .inr ⟨i,hi,?_⟩
  intro x hx
  dsimp only; rw [out_get (v x) j (by rwa [span x hx]),span x hx,q x hx]

def Projected (m L : Nat) (q : Bits → Tape) :=
  (∀ x, Binary m x → (q x).length=L) ∧
  ∀ j, j<L → Terminal m (fun x => (q x).get? j)

theorem terminal_congr {f g : Bits → Option Char3} (h : Terminal m f)
    (same : ∀ x, Binary m x → g x=f x) : Terminal m g := by
  rcases h with ⟨z,eq⟩|⟨i,hi,eq⟩
  · exact .inl ⟨z,fun x hx => (same x hx).trans (eq x hx)⟩
  exact .inr ⟨i,hi,fun x hx => (same x hx).trans (eq x hx)⟩
end WeightProjection

namespace WeightProjection
open SizeGate (Char3 Tape value bits width encode)
variable {m L N : Nat} {x : Bits} {v g : Bits → Nat}

theorem join_bits (h : Wired m v) (f : ∀ x, Binary m x → width (v x)=L)
    (u : Wired m g) (t : ∀ x, Binary m x → width (g x)=N) :
    Projected m (L+N+1) (fun x => encode .binary (v x) (g x)) := by
  constructor
  · intro x hx
    rw [SizeGate.binary_len,f x hx,t x hx]
  intro j hj
  by_cases left : j<L
  · apply terminal_congr (terminal_of_wire h f j left)
    intro x hx
    dsimp only [encode,SizeGate.field]
    rw [List.get?_append (by simp [f x hx,left])]
  have prev : ∀ x, Binary m x →
      (encode .binary (v x) (g x)).get? j=
        (Char3.sep::(bits (g x)).map Char3.bit).get? (j-L) := by
    intro x hx
    dsimp only [encode,SizeGate.field]
    have len : ((bits (v x)).map Char3.bit).length=L := by simp [f x hx]
    rw [List.get?_append_right (by rw [len];omega),len]
  by_cases sep : j=L
  · refine Or.inl ⟨.sep,?_⟩
    intro x hx
    dsimp only
    rw [prev x hx,show j-L=0 by omega]
    rfl
  apply terminal_congr (terminal_of_wire u t (j-L-1) (by omega))
  intro x hx
  dsimp only
  rw [prev x hx,show j-L=(j-L-1)+1 by omega,List.get?_cons_succ,Nat.add_sub_cancel]

def query (m r t : Nat) (x : Bits) := encode .binary (dim m r x) (threshold m r t x)
theorem wires {m t : Nat} (r : Nat) (ht : t<m) : Projected m (4*top m r+3) (query m r t) := by
  have h := dim_output m r
  have f := k_output r ht
  have v := join_bits h.1 (fun x hx => (h.2 x hx).2.2) f.1 (fun x hx => (f.2 x hx).2.2)
  have eq : pitch m r*H m r+1+(pitch m r*(3*H m r)+1)+1=4*top m r+3 := by
    rw [top,Nat.mul_left_comm (pitch m r) 3];omega
  rw [eq] at v
  exact v

end WeightProjection
#print axioms WeightProjection.join_bits
#print axioms WeightProjection.wires
