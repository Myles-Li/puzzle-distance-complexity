-- SPDX-License-Identifier: MIT
-- 仅按固定大小记录计费。列表拼接、截取和查找都逐项计费。
import MDFCompile
import MDBudget
namespace MDBudget.Input
open MDFlow MDFlow.Input DirectedTRVB
variable {A B : Type}

def append : List A → List A → Bill (List A)
  | [],ys => .one ys
  | x::xs,ys => let t := append xs ys; ⟨x::t.val,t.time+1⟩

theorem append_ok (xs ys : List A) :
    (append xs ys).val=xs++ys ∧ (append xs ys).time=xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => simp [append,ih.1,ih.2]

def size : List A → Bill Nat
  | [] => .one 0
  | _::xs => let t := size xs; ⟨t.val+1,t.time+1⟩

theorem size_ok (xs : List A) :
    (size xs).val=xs.length ∧ (size xs).time=xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ ih => simp [size,ih.1,ih.2]

def collect (f : A → Bill (List B)) : List A → Bill (List B)
  | [] => .one []
  | x::xs =>
    let h := f x
    let t := collect f xs
    let r := append h.val t.val
    ⟨r.val,h.time+t.time+r.time+1⟩

theorem collect_val (f : A → Bill (List B)) (xs : List A) :
    (collect f xs).val=gather (fun x => (f x).val) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [collect,gather];simp only [(append_ok _ _).1,ih]

theorem collect_time (f : A → Bill (List B)) (xs : List A) (k : Nat)
    (h : ∀ x,x∈xs → (f x).time+(f x).val.length≤k) :
    (collect f xs).time≤(k+2)*xs.length+1 := by
  induction xs with
  | nil => simp [collect,Bill.one]
  | cons x xs ih =>
    have a := h x (List.mem_cons_self _ _)
    have b := ih (fun i m => h i (List.mem_cons_of_mem x m))
    rw [collect,List.length_cons,Nat.mul_succ]
    simp only [(append_ok _ _).2]
    omega

def keep (f : A → Bill Bool) : List A → Bill (List A)
  | [] => .one []
  | x::xs =>
    let h := f x
    let t := keep f xs
    ⟨if h.val then x::t.val else t.val,h.time+t.time+1⟩

theorem keep_val (f : A → Bill Bool) (xs : List A) :
    (keep f xs).val=xs.filter (fun i => (f i).val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [keep,List.filter_cons]; simp only [ih]

theorem keep_time (f : A → Bill Bool) (xs : List A) (k : Nat)
    (h : ∀ x,(f x).time≤k) :
    (keep f xs).time≤(k+1)*xs.length+1 ∧ (keep f xs).val.length≤xs.length := by
  induction xs with
  | nil => simp [keep,Bill.one]
  | cons x xs ih =>
    have a := h x
    rw [keep,List.length_cons,Nat.mul_succ]
    dsimp only
    split <;> (try simp only [List.length_cons]) <;> omega

def get : (xs : List A) → Fin xs.length → Bill A
  | [],i => nomatch i
  | x::_,⟨0,_⟩ => .one x
  | _::xs,⟨j+1,h⟩ =>
    let t := get xs ⟨j,Nat.lt_of_succ_lt_succ h⟩
    ⟨t.val,t.time+1⟩

theorem get_ok (xs : List A) (i : Fin xs.length) :
    (get xs i).val=xs.get i ∧ (get xs i).time≤xs.length := by
  induction xs with
  | nil => exact nomatch i
  | cons x xs ih =>
    obtain ⟨j,h⟩ := i
    cases j with
    | zero => exact ⟨rfl,by simp [get,Bill.one]⟩
    | succ j =>
      obtain ⟨a,b⟩ := ih ⟨j,Nat.lt_of_succ_lt_succ h⟩
      exact ⟨a,Nat.succ_le_succ b⟩

def find [DecidableEq A] (p : A) : List (A × A) → Bill A
  | [] => .one p
  | (x,y)::xs =>
    if x=p then .one y else
    let t := find p xs
    ⟨t.val,t.time+1⟩

theorem find_ok [DecidableEq A] (p : A) (xs : List (A × A)) :
    (find p xs).val=lookupKey Prod.fst Prod.snd p xs ∧
    (find p xs).time≤xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons h xs ih =>
    obtain ⟨x,y⟩ := h
    by_cases a : x=p
    · simp [find,lookupKey,a,Bill.one]
    simp [find,lookupKey,a,ih.1]
    omega

#print axioms collect_time
#print axioms get_ok
end MDBudget.Input
