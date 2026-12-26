-- SPDX-License-Identifier: MIT
-- 无重复枚举的和不依赖列表顺序。全程用自然数，避免对差额误作截断。
import MDSize
import Budget
namespace MDGrid
open DirectedTRVB OptimalSearch
variable {A B : Type}

def mass (f : A → Nat) (l : List A) := total (l.map f)
namespace mass
variable (f g : A → Nat)
theorem cons (x : A) (l : List A) : mass f (x::l) = f x + mass f l := rfl
theorem nil : mass f [] = 0 := rfl

theorem join (l r : List A) : mass f (l++r) = mass f l + mass f r := by
  induction l with
  | nil => simp [nil]
  | cons x l ih =>
    rw [List.cons_append,cons,cons,ih,Nat.add_assoc]

theorem collect (p : B → List A) (l : List B) :
    mass f (gather p l) = mass (fun x => mass f (p x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [gather,join,ih,cons]

theorem add (l : List A) :
    mass (fun x => f x+g x) l = mass f l + mass g l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [cons,cons,cons,ih]; omega

theorem muli (k : Nat) (l : List A) :
    mass (fun x => k*f x) l = k*mass f l := by
  induction l with
  | nil => simp [nil]
  | cons x l ih =>
    rw [cons,cons,ih,Nat.mul_add]

theorem const (k : Nat) (l : List A) : mass (fun _ => k) l=k*l.length := by
  induction l with
  | nil => simp [nil]
  | cons x l ih =>
    rw [cons,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem map (j : B → A) (l : List B) :
    mass f (l.map j)=mass (fun x => f (j x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,cons,cons,ih]

theorem same {f g : A → Nat} (h : ∀ x, f x=g x) (l : List A) : mass f l=mass g l :=
  congrArg (fun u => mass u l) (funext h)

theorem sub {l r : List A} (a : Apart l) (s : ∀ x ∈ l, x∈r) :
    mass f l ≤ mass f r := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    obtain ⟨u,v,rfl⟩ := trim (s x (by simp))
    have keep (y) (m : y∈l) : y∈u++v := by
      rcases mem_plus.mp (s y (List.mem_cons_of_mem _ m)) with hm|hm
      · exact mem_plus.mpr (.inl hm)
      exact mem_plus.mpr (.inr ((List.mem_cons.mp hm).resolve_left (fun e => a.1 (e ▸ m))))
    have q := ih a.2 keep
    rw [join] at q
    rw [cons,join,cons]
    omega

theorem eq (l r : Enum A) : mass f l.seq=mass f r.seq :=
  Nat.le_antisymm (sub f l.clean (fun _ _ => r.every _)) (sub f r.clean (fun _ _ => l.every _))

theorem balance {f g u v : A → Nat} (h : ∀ x, f x+g x=u x+v x) (l : List A) :
    mass f l+mass g l=mass u l+mass v l := by
  rw [← add,← add]
  exact same h l

end mass

end MDGrid
