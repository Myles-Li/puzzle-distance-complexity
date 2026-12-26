-- SPDX-License-Identifier: MIT
-- 规范二进制，尺寸字段的一元或二元写法及严格解码。空串和畸形串拒绝。
import Threshold
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

namespace SizeGate
open Threshold

def width (x : Nat) := x.log2 + 1
theorem in_width (x : Nat) : x < 2^width x := Nat.lt_log2_self
theorem width_small (x : Nat) : width x ≤ x+1 := Nat.succ_le_succ (Nat.log2_le_self _)
theorem width_pos (x : Nat) : 0 < width x := Nat.succ_pos _
theorem width_le {x d : Nat} (h : x<2^d) (hd : 0<d) : width x≤d := by
  by_cases e : x=0
  · subst x; exact hd
  exact (Nat.log2_lt e).mpr h

def value : Bits → Nat
  | [] => 0
  | b::xs => if b then 2^xs.length+value xs else value xs
def put : Nat → Nat → Bits
  | 0, _ => []
  | d+1, x =>
    if x<2^d then false::put d x else true::put d (x-2^d)
def bits (x : Nat) := put (width x) x

@[simp] theorem put_len (d x : Nat) : (put d x).length=d := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => rw [put]; split <;> simp [ih]
@[simp] theorem bits_len (x : Nat) : (bits x).length=width x := put_len _ _
theorem put_ok (d x : Nat) (h : x<2^d) : value (put d x)=x := by
  induction d generalizing x with
  | zero => have : x=0 := by simp at h; omega
            subst x; rfl
  | succ d ih =>
    rw [Nat.pow_succ] at h
    rw [put]
    split
    · rename_i hx
      simpa [value] using ih x hx
    · simp only [value,if_true,put_len]
      rw [ih (x-2^d) (by omega)]; omega
@[simp] theorem bits_ok (x : Nat) : value (bits x)=x := put_ok _ _ (in_width x)
theorem fits (x : Bits) : value x<2^x.length := by
  induction x with
  | nil => decide
  | cons b x ih =>
    rw [List.length_cons,Nat.pow_succ]
    cases b <;> simp only [value,if_true,Bool.false_eq_true,if_false] <;> omega
theorem put_value (x : Bits) : put x.length (value x)=x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    have h := fits x
    cases b
    · simp [value,put,h,ih]
    simp [value,put,show ¬2^x.length+value x < 2^x.length by omega,show 2^x.length+value x-2^x.length=value x by omega,ih]

-- 用最高位与单独的零说明该规范编码恰为不带前导零的标准记数。
theorem canonical (x : Bits) :
    bits (value x)=x ↔ x=[false] ∨ ∃ y, x=true::y := by
  cases x with
  | nil =>
    have h : bits (value [])≠[] := by
      intro e; have he := congrArg List.length e
      rw [bits_len,List.length_nil] at he
      have := width_pos (value []); omega
    simp [h]
  | cons b y =>
    cases b with
    | false =>
      cases y with
      | nil => exact ⟨fun _ => Or.inl rfl,fun _ => by decide⟩
      | cons c z =>
        have h : bits (value (false::c::z))≠false::c::z := by
          have h := width_le (fits (c::z)) (by simp)
          intro e; have he := congrArg List.length e
          rw [bits_len,List.length_cons] at he
          have u : value (false::c::z)=value (c::z) := rfl
          rw [u] at he; omega
        simp [h]
    | true =>
      have hi := width_le (fits (true::y)) (by simp)
      have lo : y.length ≤ (value (true::y)).log2 := by
        have low : 2^y.length ≤ value (true::y) := by simp [value]; omega
        have nz : value (true::y)≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) low)
        apply Nat.le_of_not_gt
        intro e
        exact Nat.not_lt_of_ge low ((Nat.log2_lt nz).mp e)
      have e : width (value (true::y))=(true::y).length := by
        unfold width at *; simp only [List.length_cons] at *; omega
      have he : bits (value (true::y))=true::y := by rw [bits,e,put_value]
      simp [he]

inductive Char3 where
  | bit : Bool → Char3
  | sep : Char3
  deriving DecidableEq
abbrev Tape := List Char3
inductive Mode where
  | unary | binary
  deriving DecidableEq
open Mode

def field : Mode → Nat → Bits
  | unary,n => List.replicate n true
  | binary,n => bits n

def encode (mode : Mode) (n k : Nat) : Tape :=
  (field mode n).map Char3.bit ++ Char3.sep::(bits k).map Char3.bit

def suffix : Tape → Option Bits
  | [] => some []
  | .sep::_ => none
  | .bit b::w => (suffix w).map (b::.)
def cut : Tape → Option (Bits × Bits)
  | [] => none
  | .sep::w => (suffix w).map (fun k => ([],k))
  | .bit b::w => (cut w).map (fun r => (b::r.1,r.2))

theorem suffix_code (xs : Bits) : suffix (xs.map Char3.bit)=some xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [suffix,ih]
theorem cut_code (mode : Mode) (n k : Nat) :
    cut (encode mode n k)=some (field mode n,bits k) := by
  unfold encode
  generalize field mode n = xs
  induction xs with
  | nil => simp [cut,suffix_code]
  | cons b xs ih => simp [cut,ih]

def getN : Mode → Bits → Nat
  | unary, xs => xs.length
  | binary,xs => value xs
def parse (mode : Mode) (w : Tape) : Option (Nat × Nat) :=
  match cut w with
  | none => none
  | some (x,y) =>
    let n := getN mode x
    let k := value y
    if 2≤n ∧ w=encode mode n k then some (n,k) else none

theorem parse_code (mode : Mode) (n k : Nat) (h : 2≤n) : parse mode (encode mode n k)=some (n,k) := by
  have hn : getN mode (field mode n)=n := by cases mode <;> simp [field,getN]
  simp [parse,cut_code,hn,h]

theorem parse_iff (mode : Mode) (w : Tape) (n k : Nat) :
    parse mode w=some (n,k) ↔ 2≤n ∧ w=encode mode n k := by
  constructor
  · intro h
    unfold parse at h
    cases hx : cut w with
    | none => simp [hx] at h
    | some z =>
      obtain ⟨x,y⟩ := z
      simp only [hx] at h
      split at h
      · rename_i ok
        have e := Option.some.inj h
        cases e; exact ok
      contradiction
  rintro ⟨hn,rfl⟩; exact parse_code _ _ _ hn

@[simp] theorem unary_len (n k : Nat) : (encode unary n k).length=n+width k+1 := by
  simp [encode,field]; omega
@[simp] theorem binary_len (n k : Nat) : (encode binary n k).length=width n+width k+1 := by
  simp [encode,field]; omega

theorem parsed_size {mode : Mode} {w : Tape} {n k : Nat}
    (h : parse mode w=some (n,k)) :
    2≤n ∧ width k≤w.length ∧
      (mode=unary → n≤w.length) ∧ (mode=binary → width n+width k≤w.length) := by
  obtain ⟨hn,rfl⟩ := (parse_iff _ _ _ _).mp h
  cases mode <;> simp [hn] <;> omega

-- 固定尺寸所需的唯一性质为向更大阈值封闭。没有假定 D 随尺寸增加。
abbrev Pred := Nat → Nat → Prop
def Gate (P : Pred) (mode : Mode) (w : Tape) : Prop :=
  match parse mode w with
  | none => False
  | some (n,k) => P n k

def Up (P : Pred) := ∀ n k l, k≤l → P n k → P n l
def threshold (D : Nat → Nat) : Pred := fun n k => D n≤k
theorem threshold_up (D : Nat → Nat) : Up (threshold D) :=
  fun _ _ _ h e => Nat.le_trans e h

theorem gate_spelling (P : Pred) (mode : Mode) (w : Tape) :
    Gate P mode w ↔ ∃ n k, 2≤n ∧ w=encode mode n k ∧ P n k := by
  constructor
  · intro h
    unfold Gate at h
    cases e : parse mode w with
    | none => simp [e] at h
    | some z =>
      obtain ⟨n,k⟩ := z
      obtain ⟨hn,hw⟩ := (parse_iff _ _ _ _).mp e
      exact ⟨n,k,hn,hw,by simpa [e] using h⟩
  rintro ⟨n,k,hn,rfl,h⟩
  simpa only [Gate,parse_code mode n k hn] using h

end SizeGate
#print axioms SizeGate.canonical
#print axioms SizeGate.parse_iff
#print axioms SizeGate.gate_spelling
