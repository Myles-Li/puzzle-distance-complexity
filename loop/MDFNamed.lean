-- SPDX-License-Identifier: MIT
-- 可执行源输入校验。变量声明允许任意整数名，包括从未在子句中出现的名字。
import MDFShortReader
namespace MDBudget.Named
open DirectedTRVB MDFlow.Input
set_option maxHeartbeats 500000

structure Form where
  names : List Int
  rows : Raw

def Well (s : Form) :=
  Apart s.names ∧ ∀ c∈s.rows,c.length≤3 ∧ ∀ a∈c,a.1∈s.names

def contains (i : Int) : List Int → Bill Bool
  | [] => .one false
  | x::xs =>
    if i=x then .one true else
    let u := contains i xs
    ⟨u.val,u.time+1⟩

theorem contains_ok (i : Int) (xs : List Int) :
    ((contains i xs).val=true ↔ i∈xs) ∧ (contains i xs).time≤xs.length+1 := by
  induction xs with
  | nil => simp [contains,Bill.one]
  | cons x xs ih =>
    by_cases e : i=x
    · simp [contains,e,Bill.one]
    simp only [contains,if_neg e,List.length_cons,List.mem_cons,e,false_or]
    exact ⟨ih.1,Nat.succ_le_succ ih.2⟩

def distinct : List Int → Bill Bool
  | [] => .one true
  | i::xs =>
    let a := contains i xs
    let b := distinct xs
    ⟨!a.val && b.val,a.time+b.time+1⟩

theorem distinct_ok (xs : List Int) :
    ((distinct xs).val=true ↔ Apart xs) ∧ (distinct xs).time≤(xs.length+1)*(xs.length+1) := by
  induction xs with
  | nil => simp [distinct,Apart,Bill.one]
  | cons x xs ih =>
    have c := contains_ok x xs
    have e : (!(contains x xs).val)=true ↔ x∉xs := by
      rw [←c.1];cases (contains x xs).val <;> decide
    simp only [distinct,Bool.and_eq_true,e,ih.1,List.length_cons,Nat.mul_succ,Nat.succ_mul]
    refine ⟨Iff.rfl,?_⟩
    simp only [Nat.mul_succ,Nat.succ_mul] at ih
    omega

def every {A : Type} (p : A → Bill Bool) : List A → Bill Bool
  | [] => .one true
  | x::xs =>
    let a := p x
    let b := every p xs
    ⟨a.val && b.val,a.time+b.time+1⟩

theorem every_ok {A : Type} (p : A → Bill Bool) (P : A → Prop) (k : Nat)
    (h : ∀ x,((p x).val=true ↔ P x) ∧ (p x).time≤k) (xs : List A) :
    ((every p xs).val=true ↔ ∀ x∈xs,P x) ∧ (every p xs).time≤(k+1)*xs.length+1 := by
  induction xs with
  | nil => simp [every,Bill.one]
  | cons x xs ih =>
    have u := h x
    simp only [every,Bool.and_eq_true,u.1,ih.1,List.length_cons,Nat.mul_succ]
    exact ⟨by simp,by omega⟩

def short : Clause → Bool
  | _::_::_::_::_ => false
  | _ => true

theorem short_ok (c : Clause) : short c=true ↔ c.length≤3 := by
  rcases c with _|⟨_,_|⟨_,_|⟨_,_|⟨_,_⟩⟩⟩⟩ <;> simp [short]

def legal (ns : List Int) (c : Clause) : Bill Bool :=
  if short c then
    let a := every (fun l : Lit => contains l.1 ns) c
    ⟨a.val,a.time+1⟩
  else .one false

theorem legal_ok (ns : List Int) (c : Clause) :
    ((legal ns c).val=true ↔ c.length≤3 ∧ ∀ a∈c,a.1∈ns) ∧ (legal ns c).time≤3*ns.length+8 := by
  by_cases e : short c=true
  · have a := every_ok (fun l : Lit => contains l.1 ns) (fun l => l.1∈ns) (ns.length+1)
      (fun _ => contains_ok _ _) c
    have l := (short_ok c).mp e
    have b := Nat.mul_le_mul_left (ns.length+1+1) l
    simp only [legal,e,if_true,l,true_and]
    exact ⟨a.1,by omega⟩
  have n := mt (short_ok c).mpr e
  simp [legal,e,n,Bill.one]

def valid (s : Form) :=
  let a := distinct s.names
  let b := every (legal s.names) s.rows
  Bill.mk (a.val && b.val) (a.time+b.time+1)

def budget (v m : Nat) := (v+1)*(v+1)+(3*v+9)*m+2

theorem valid_ok (s : Form) :
    ((valid s).val=true ↔ Well s) ∧
    (valid s).time≤budget s.names.length s.rows.length := by
  have a := distinct_ok s.names
  have b := every_ok (legal s.names) (fun c => c.length≤3 ∧ ∀ l∈c,l.1∈s.names)
    (3*s.names.length+8) (legal_ok s.names) s.rows
  simp only [valid,Well,Bool.and_eq_true,a.1,b.1,budget]
  rw [show 3*s.names.length+8+1=3*s.names.length+9 by omega] at b
  exact ⟨trivial,by omega⟩

#print axioms valid_ok
end MDBudget.Named
