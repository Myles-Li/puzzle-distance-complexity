-- SPDX-License-Identifier: MIT
-- 不相交事件的相对次序在逐事件替换后保持。
import MDFPriorityRoute
namespace MDFlow.Priority
open MDScene Port DirectedTRVB
variable {A B : Type} {x y : A} {xs : List A}

theorem compare (a : x∈xs) (b : y∈xs) (d : x≠y) :
    Before x y xs ∨ Before y x xs := by
  induction xs with
  | nil => contradiction
  | cons t xs ih =>
    rcases List.mem_cons.mp a with rfl|h
    · exact .inl (before_cons.mpr (.inl ⟨rfl,(List.mem_cons.mp b).resolve_left (Ne.symm d)⟩))
    rcases List.mem_cons.mp b with rfl|k
    · exact .inr (before_cons.mpr (.inl ⟨rfl,h⟩))
    exact (ih h k).imp (fun p => before_cons.mpr (.inr p)) (fun p => before_cons.mpr (.inr p))

theorem grow {f : A → List B} {i j : B} (h : Before x y xs) (a : i∈f x) (b : j∈f y) :
    Before i j (gather f xs) := by
  induction xs with
  | nil => obtain ⟨l,r,h,_⟩ := h;cases l <;> contradiction
  | cons z xs ih =>
    rw [gather]
    rcases before_cons.mp h with ⟨rfl,m⟩|t
    · exact Before.join a (mem_gather.mpr ⟨y,m,b⟩)
    · exact (ih t).left _

theorem inside {f : A → List B} {i j : B} (h : x∈xs) (a : Before i j (f x)) :
    Before i j (gather f xs) := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    rw [gather]
    rcases List.mem_cons.mp h with rfl|m
    · exact a.right _
    · exact (ih m).left _

theorem reflect {f : A → List B} {i j : B} (h : Apart (gather f xs))
    (mx : x∈xs) (my : y∈xs) (d : x≠y) (a : i∈f x) (b : j∈f y) :
    Before i j (gather f xs) ↔ Before x y xs := by
  refine ⟨fun u => ?_,fun t => grow t a b⟩
  exact (compare mx my d).resolve_right (fun g => u.asymm h (grow g b a))

variable {V C : Type} (S : Schema V C) (ρ : Gate V C → Bool)

theorem present (x : Event V C) : lift x∈piece S ρ x := by
  exact mem_plus.mpr (.inl (mem_plus.mpr (.inr (List.mem_cons_self _ _))))

theorem post_mem {x : Event V C} {i : New V C} (m : i∈later S (out ρ x)) :
    i∈piece S ρ x := mem_plus.mpr (.inr m)

theorem pre_mem {x : Event V C} {i : New V C} (m : i∈prior S x) :
    i∈piece S ρ x := mem_plus.mpr (.inl (mem_plus.mpr (.inl m)))

variable [DecidableEq V] [DecidableEq C]

theorem order {p q : Event V C} {i j : New V C} (d : p≠q)
    (a : i∈piece S ρ p) (b : j∈piece S ρ q) :
    Before i j (word S ρ) ↔ Before p q (S.word ρ) :=
  reflect (route S ρ).clean (S.all_ports ρ p) (S.all_ports ρ q) d a b

theorem contains {p : Event V C} {i : New V C} (h : i∈piece S ρ p) :
    i∈word S ρ := mem_gather.mpr ⟨p,S.all_ports ρ p,h⟩

#print axioms order
end MDFlow.Priority
