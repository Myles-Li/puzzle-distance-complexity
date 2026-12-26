-- SPDX-License-Identifier: MIT
-- 有限清单的延长、剩余点及极小元。下标从零开始。
import models.GridTotal
namespace Freight
open SlideCore SharedLine

variable {α : Type} {N n i : Nat} {f : Nat → α} {x y : α}

def push (N : Nat) (f : Nat → α) (x : α) : Nat → α :=
  fun j => if j = N then x else f j

@[simp] theorem push_here : push N f x N = x := by simp [push]

theorem push_old (hi : i < N) : push N f x i = f i := by
  rw [push,if_neg (Nat.ne_of_lt hi)]

theorem push_cov : Covers (N+1) (push N f x) y ↔ Covers N f y ∨ x = y := by
  constructor
  · rintro ⟨j,hj,e⟩
    by_cases eq : j = N
    · subst j; rw [push_here] at e; exact Or.inr e
    · rw [push_old (by omega : j < N)] at e
      exact Or.inl ⟨j,by omega,e⟩
  · rintro (⟨j,hj,e⟩|e)
    · exact ⟨j,by omega,(push_old hj).trans e⟩
    · exact ⟨N,by omega,push_here.trans e⟩

theorem push_sep (h : Sep N f) (new : ¬ Covers N f x) : Sep (N+1) (push N f x) := by
  intro i j hi hj e
  by_cases u : i = N
  · subst i
    by_cases v : j = N
    · exact v.symm
    rw [push_here,push_old (by omega : j < N)] at e
    exact False.elim (new ⟨j,by omega,e.symm⟩)
  have ii : i < N := by omega
  rw [push_old ii] at e
  by_cases v : j = N
  · subst j; rw [push_here] at e
    exact False.elim (new ⟨i,ii,e⟩)
  have jj : j < N := by omega
  rw [push_old jj] at e
  exact h _ _ ii jj e

theorem push_all {P : α → Prop} (h : ∀ i, i < N → P (f i)) (hx : P x) :
    ∀ i, i < N+1 → P (push N f x i) := by
  intro i hi
  by_cases e : i=N
  · subst i; rw [push_here]; exact hx
  rw [push_old (by omega : i<N)]
  exact h _ (by omega)

theorem push_weight (w : α → Nat) :
    total (N+1) (fun i => w (push N f x i)) = total N (fun i => w (f i)) + w x := by
  rw [total,push_here]
  exact congrArg (· + w x) (total_change _ fun i hi => by rw [push_old hi])

def Pending (n N : Nat) (F : Nat → Cell) (p : Cell) : Prop :=
  inside n p ∧ ¬ Covers N F p

variable {F : Nat → Cell} {p q : Cell}

theorem pending_next : Pending n (N+1) (push N F q) p ↔ Pending n N F p ∧ q ≠ p := by
  unfold Pending; rw [push_cov]
  constructor
  · exact fun h => ⟨⟨h.1,fun a => h.2 (Or.inl a)⟩,fun e => h.2 (Or.inr e)⟩
  · exact fun h => ⟨h.1.1,fun a => a.elim h.1.2 h.2⟩

theorem fresh (h : N < n*n) (F : Nat → Cell) : ∃ q, Pending n N F q := by
  apply Classical.byContradiction
  intro no
  have all (i) (hi : i < n*n) : Covers N F (square n i) := by
    apply Classical.byContradiction
    intro absent
    exact no ⟨_,square_inside hi,absent⟩
  exact (Nat.not_le_of_lt h) (inc_card (square_sep n) all)

theorem full (d : Sep N F) (ok : ∀ i, i < N → inside n (F i)) (h : n*n ≤ N)
    (hp : inside n p) : Covers N F p := by
  apply Classical.byContradiction
  intro new
  have := bounded (push_sep d new) (push_all ok hp)
  omega

theorem minimum {P : α → Prop} (v : α → Nat) (nonempty : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → v x ≤ v y := by
  have aux (m : Nat) : (∃ x, P x ∧ v x ≤ m) → ∃ x, P x ∧ ∀ y, P y → v x ≤ v y := by
    induction m with
    | zero =>
      rintro ⟨x,hx,u⟩
      exact ⟨x,hx,by intro y _; omega⟩
    | succ m ih =>
      rintro ⟨x,hx,u⟩
      by_cases e : ∃ z, P z ∧ v z ≤ m
      · exact ih e
      exact ⟨x,hx,fun y hy => by
        have h : ¬ v y ≤ m := fun a => e ⟨y,hy,a⟩
        omega⟩
  obtain ⟨x,hx⟩ := nonempty
  exact aux (v x) ⟨x,hx,Nat.le_refl _⟩

end Freight

