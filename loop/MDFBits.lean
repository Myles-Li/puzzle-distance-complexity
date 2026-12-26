-- SPDX-License-Identifier: MIT
-- 无重复列表的基数定义，以及通过显式双射传递基数。
import MDFBipartite
namespace MDFlow.Bip
open DirectedTRVB
variable {A B : Type}

def Card (P : A → Prop) (k : Nat) : Prop :=
  ∃ xs : List A,Apart xs ∧ (∀ i,i∈xs ↔ P i) ∧ xs.length=k

theorem match_image {xs : List A} (d : Apart xs) {f : A → B}
    (h : ∀ x, x∈xs → ∀ y,y∈xs → f x=f y → x=y) : Apart (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,ih d.2 (fun i a j b => h i (List.mem_cons_of_mem _ a) j (List.mem_cons_of_mem _ b))⟩
    intro bad
    obtain ⟨y,m,e⟩ := List.mem_map.mp bad
    have t := h y (List.mem_cons_of_mem x m) x (List.mem_cons_self _ _) e
    subst y
    exact d.1 m

theorem transfer {P : A → Prop} {Q : B → Prop} {k : Nat} (c : Card P k)
    (f : A → B) (g : B → A) (fg : ∀ x,P x → Q (f x) ∧ g (f x)=x)
    (gf : ∀ y,Q y → P (g y) ∧ f (g y)=y) : Card Q k := by
  obtain ⟨xs,d,m,rfl⟩ := c
  refine ⟨xs.map f,match_image d ?_,?_,List.length_map _ _⟩
  · intro x a y b e
    exact (fg x ((m x).mp a)).2.symm.trans ((congrArg g e).trans (fg y ((m y).mp b)).2)
  intro y
  rw [List.mem_map]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact (fg x ((m x).mp h)).1
  exact fun h => ⟨g y,(m _).mpr (gf y h).1,(gf y h).2⟩

#print axioms transfer
end MDFlow.Bip
