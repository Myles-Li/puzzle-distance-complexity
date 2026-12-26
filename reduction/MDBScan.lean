-- SPDX-License-Identifier: MIT
import MDBudget
/-!
顺序拼接与线性查表。拼接另计一次求长度和一次表头复制，
因此即使没有预存长度，总成本仍覆盖实际遍历。
-/
namespace MDBudget.Bill
variable {A B : Type}

def gather (f : A → Bill (List B)) : List A → Bill (List B)
  | [] => ⟨[],1⟩
  | x::xs =>
    let u := f x
    let v := gather f xs
    ⟨u.val++v.val,u.time+v.time+2*u.val.length+2⟩

theorem gather_time (f : A → Bill (List B)) (xs : List A) (k m : Nat)
    (cap : ∀ x,x∈xs → (f x).time≤k) (size : ∀ x,x∈xs → (f x).val.length≤m) :
    (gather f xs).time≤(k+2*m+2)*xs.length+1 := by
  induction xs with
  | nil => simp [gather]
  | cons x xs ih =>
    have h := cap x (List.mem_cons_self _ _)
    have s := size x (List.mem_cons_self _ _)
    have t := ih (fun i q => cap i (List.mem_cons_of_mem _ q))
      (fun i q => size i (List.mem_cons_of_mem _ q))
    rw [gather,List.length_cons,Nat.mul_succ]
    dsimp only
    omega

variable [DecidableEq A]

def seek (x : A) (base : B) : List (A × B) → Bill B
  | [] => ⟨base,1⟩
  | (i,v)::xs =>
    if x=i then ⟨v,1⟩ else
      let r := seek x base xs
      ⟨r.val,r.time+1⟩

theorem seek_time (x : A) (base : B) (xs : List (A × B)) :
    (seek x base xs).time ≤ xs.length+1 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p xs ih =>
    obtain ⟨i,v⟩ := p
    rw [seek,List.length_cons]
    split <;> dsimp only <;> omega

theorem seek_spec (x : A) (base : B) (is : List A) (f : A → B) (h : x∈is) :
    (seek x base (is.map (fun i => (i,f i)))).val=f x := by
  induction is with
  | nil => cases h
  | cons i is ih =>
    rw [List.map_cons,seek]
    split
    · subst i; rfl
    · exact ih ((List.mem_cons.mp h).resolve_left (by assumption))

end MDBudget.Bill
