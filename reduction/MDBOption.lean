-- SPDX-License-Identifier: MIT
import MDBLinear
import MDFParsimonious
/-!
重编码抽象见证，覆盖 NAND 电路和带一个指定见证的扩展。
这里的 none 是真实的额外严格见证，与网络的付费保底位分开。
-/
namespace MDBudget.Match
open MDFlow.Bip MDFlow.Bip.Source MDJoin
set_option maxHeartbeats 2200000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 2000
variable {A B T C : Type} [DecidableEq T] [DecidableEq C]
  {N : MDFlow.Net T C} {P : A → Prop} {f : A → T → Bool}
  {g : (T → Bool) → A} {xs : A → List (MDFlow.Port T C)}

theorem Law.pull (r : Law N P f g xs) (Q : B → Prop) (s : B → A) (t : A → B)
    (go : ∀ b,Q b → P (s b) ∧ t (s b)=b)
    (back : ∀ a,P a → Q (t a) ∧ s (t a)=a) :
    Law N Q (f ∘ s) (t ∘ g) (xs ∘ s) where
  forward b q := by
    obtain ⟨p,k⟩ := go b q
    obtain ⟨v,o,e⟩ := r.forward _ p
    exact ⟨v,o,(congrArg t e).trans k⟩
  reverse ρ ys v o := by
    obtain ⟨p,k⟩ := r.reverse _ _ v o
    obtain ⟨q,e⟩ := back _ p
    exact ⟨q,(congrArg f e).trans k⟩

def bonus (P : A → Prop) : Option A → Prop
  | none => True
  | some a => P a

theorem bonus_card {k : Nat} (c : Card P k) : Card (bonus P) (k+1) := by
  obtain ⟨l,d,m,rfl⟩ := c
  refine ⟨none::l.map some,⟨by simp,MDFlow.apart_image d (fun _ _ => Option.some.inj)⟩,
    ?_,by simp⟩
  rintro (_|a) <;> simp [bonus,m]

section Bonus
variable {u : Option A → T → Bool} {v : (T → Bool) → Option A}
  {ys : Option A → List (MDFlow.Port T C)} (r : Law N (bonus P) u v ys)

theorem Law.designated : shortest N (write N u ys none) := r.known trivial

theorem Law.alternative :
    (∃ ds, shortest N ds ∧ ds≠write N u ys none) ↔ (∃ a,P a) := by
  rw [r.another (a:=none) trivial]
  constructor
  · rintro ⟨_|a,h,ne⟩
    · contradiction
    exact ⟨a,h⟩
  exact fun ⟨a,h⟩ => ⟨some a,h,by simp⟩

theorem Law.one_more {k : Nat} (c : Card P k) :
    Card (shortest N) (k+1) ∧ Arrow.Manhattan (side N) (start N)=k+1 :=
  ⟨r.shortest_count (a:=none) (bonus_card c) trivial,r.census (bonus_card c)⟩

theorem Law.remainder :
    (∀ a,P a → (shortest N (write N u ys (some a)) ∧
      write N u ys (some a)≠write N u ys none) ∧ v (modes N (write N u ys (some a)))=some a) ∧
    (∀ ds,shortest N ds → ds≠write N u ys none →
      ∃ a,P a ∧ v (modes N ds)=some a ∧ write N u ys (some a)=ds) := by
  constructor
  · intro a h
    have p : bonus P (some a) := h
    refine ⟨⟨r.known p,fun e => ?_⟩,?_⟩
    · cases r.injective p (a:=some a) (b:=none) trivial e
    rw [r.exact_modes p]
    exact (r.forward _ p).2.2
  intro ds h ne
  obtain ⟨p,y⟩ := r.inverse_fast ((prices N (r.minimum (a:=none) trivial)).mp h)
  cases e : v (modes N ds) with
  | none => rw [e] at y; exact False.elim (ne y.symm)
  | some a =>
    rw [e] at p y
    exact ⟨a,p,rfl,y⟩
end Bonus

section Circuit
open MDFlow.Boolean
variable {I : Type} {q : Nat} (D : Circuit I q)
    {u : (Signal I q → Bool) → T → Bool} {v : (T → Bool) → Signal I q → Bool}
    {ys : (Signal I q → Bool) → List (MDFlow.Port T C)}

theorem Law.circuit (h : D.Ordered)
    (r : Law N (Satisfies D.triple) u v ys) :
    Law N (fun x => D.accepts x=true) (u ∘ D.eval) (Circuit.read ∘ v) (ys ∘ D.eval) :=
  r.pull _ _ _ (D.forward h) (D.backward h)
end Circuit

#print axioms Law.pull
#print axioms Law.alternative
#print axioms Law.remainder
#print axioms Law.circuit
end MDBudget.Match
