-- SPDX-License-Identifier: MIT
import MDWeightedWords
/-!
从按长度排列的计数对，识别第一个非空行的下标。
-/
namespace MDBudget.Weighted
open Digits

theorem order (k : Nat) : indices (k+1)=0::(indices k).map Nat.succ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    conv => lhs; rw [indices,ih]
    conv => rhs; rw [indices,List.map_append]
    rfl

def zero_before (g : Nat → Tally) (j : Nat) :=
  ∀ i, i<j → (g i).1+(g i).2=0

def atIndex (g : Nat → Tally) (u : Nat) :=
  zero_before g u ∧ (g u).2<(g u).1

theorem shift (g : Nat → Tally) (j : Nat) :
    zero_before g (j+1) ↔ (g 0).1+(g 0).2=0 ∧ zero_before (g ∘ Nat.succ) j := by
  constructor
  · intro t
    refine ⟨t 0 (by omega),?_⟩
    intro i u
    exact t (i+1) (Nat.succ_lt_succ u)
  rintro ⟨a,b⟩ (_|i) u
  · exact a
  exact b i (Nat.lt_of_succ_lt_succ u)

theorem earliest (g : Nat → Tally) (l : Nat) :
    first ((indices l).map g) ↔ ∃ j,j<l ∧ atIndex g j := by
  induction l generalizing g with
  | zero => simp [indices,first,Nat.not_lt_zero]
  | succ l ih =>
    rw [order,List.map_cons,List.map_map,first]
    constructor
    · split
      · rename_i e
        intro t
        obtain ⟨j,u,a,b⟩ := (ih _).mp t
        exact ⟨j+1,Nat.succ_lt_succ u,(shift _ _).mpr ⟨e,a⟩,b⟩
      intro t
      exact ⟨0,Nat.succ_pos _,fun _ k => False.elim (Nat.not_lt_zero _ k),t⟩
    rintro ⟨_|j,u,a,b⟩
    · rw [if_neg (by omega)]
      exact b
    obtain ⟨e,r⟩ := (shift _ _).mp a
    rw [if_pos e]
    exact (ih _).mpr ⟨j,Nat.lt_of_succ_lt_succ u,r,b⟩

theorem label (g : Nat → Tally) (l j : Nat) (u : j<l) (p : atIndex g j) :
    seen ((indices l).map g)=some j := by
  induction l generalizing j g with
  | zero => omega
  | succ l ih =>
    rw [order,List.map_cons,List.map_map,seen]
    obtain ⟨a,b⟩ := p
    cases j with
    | zero => rw [if_neg (by omega)]
    | succ j =>
      obtain ⟨e,r⟩ := (shift _ _).mp a
      rw [if_pos e,ih _ _ (Nat.lt_of_succ_lt_succ u) ⟨r,b⟩]
      rfl

theorem marked (g : Nat → Tally) (l k : Nat) :
    (first ((indices l).map g) ∧ seen ((indices l).map g)=some k) ↔ k<l ∧ atIndex g k := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨j,u,p⟩ := (earliest _ _).mp a
    rw [label _ _ _ u p] at b
    cases b
    exact ⟨u,p⟩
  rintro ⟨s,t⟩
  exact ⟨(earliest _ _).mpr ⟨_,s,t⟩,label _ _ _ s t⟩

#print axioms earliest
#print axioms marked
end MDBudget.Weighted
