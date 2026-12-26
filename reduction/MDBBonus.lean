-- SPDX-License-Identifier: MIT
import MDBExtra
/-! 复用见证双射，把多出一个赋值的源变换直接作用到实际空格方向串。 -/
namespace MDBudget.Match
open MDFlow.Bip MDFlow.Bip.Source MDFlow.Boolean MDJoin
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 2600
variable {A B T C : Type} [DecidableEq T] [DecidableEq C]
  {N : MDFlow.Net T C} {P : A → Prop} {f : Option A → T → Bool}
  {g : (T → Bool) → Option A} {xs : Option A → List (MDFlow.Port T C)}

theorem Law.pull_bonus (r : Law N (bonus P) f g xs) (Q : B → Prop) (s : B → A) (t : A → B)
    (go : ∀ b,Q b → P (s b) ∧ t (s b)=b)
    (back : ∀ a,P a → Q (t a) ∧ s (t a)=a) :
    Law N (bonus Q) (f ∘ Option.map s) (Option.map t ∘ g) (xs ∘ Option.map s) := by
  apply r.pull
  · rintro (_|b) h
    · exact ⟨trivial,rfl⟩
    exact ⟨(go b h).1,congrArg some (go b h).2⟩
  rintro (_|a) h
  · exact ⟨trivial,rfl⟩
  exact ⟨(back a h).1,congrArg some (back a h).2⟩

section Formula
variable {I J : Type} (F : MDFlow.Triple I J)
    {u : (Extra.Var I J → Bool) → T → Bool}
    {v : (T → Bool) → Extra.Var I J → Bool}
    {ys : (Extra.Var I J → Bool) → List (MDFlow.Port T C)}
    (r : Law N (Satisfies (Extra.add F)) u v ys)

theorem Law.added :
    Law N (bonus (Satisfies F)) (u ∘ Extra.encode F) (Extra.decode ∘ v) (ys ∘ Extra.encode F) :=
  r.pull _ _ _ (Extra.forward F) (Extra.backward F)

theorem Law.alternate [DecidableEq I] :
    let ds := write N u ys (Extra.encode F none)
    shortest N ds ∧ ((∃ w,shortest N w ∧ w≠ds) ↔ F.Sat) ∧
    Card (shortest N) (satCount F+1) ∧ Arrow.Manhattan (side N) (start N)=satCount F+1 := by
  have k := r.added F
  exact ⟨k.designated,k.alternative,k.one_more (sat_card F)⟩

theorem Law.unique_sat :
    (∀ ds,shortest N ds → ds=write N u ys (Extra.encode F none)) ↔ ¬F.Sat := by
  have k := r.added F
  constructor
  · intro h p
    obtain ⟨ds,t,e⟩ := k.alternative.mpr p
    exact e (h _ t)
  intro h ds t
  apply Classical.byContradiction
  intro ne
  exact h (k.alternative.mp ⟨ds,t,ne⟩)
end Formula

section Circuit
variable {I : Type} {q : Nat} (D : Circuit I q)
    {u : (Extra.Var (Signal I q) (Row q) → Bool) → T → Bool}
    {v : (T → Bool) → Extra.Var (Signal I q) (Row q) → Bool}
    {ys : (Extra.Var (Signal I q) (Row q) → Bool) → List (MDFlow.Port T C)}
    (r : Law N (Satisfies (Extra.add D.triple)) u v ys)

theorem Law.add_circuit (h : D.Ordered) :
    let s := Extra.encode D.triple ∘ Option.map D.eval
    let t := Option.map Circuit.read ∘ Extra.decode
    Law N (bonus (fun z => D.accepts z=true)) (u ∘ s) (t ∘ v) (ys ∘ s) :=
  (r.added D.triple).pull_bonus _ D.eval Circuit.read (D.forward h) (D.backward h)

theorem Law.circuit_alternate [DecidableEq I] (h : D.Ordered) :
    let ds := write N u ys (Extra.encode D.triple none)
    shortest N ds ∧ ((∃ w,shortest N w ∧ w≠ds) ↔ ∃ z,D.accepts z=true) ∧
    Card (shortest N) (D.number+1) ∧ Arrow.Manhattan (side N) (start N)=D.number+1 := by
  have k := r.add_circuit D h
  exact ⟨k.designated,k.alternative,k.one_more D.card⟩
end Circuit
end MDBudget.Match
