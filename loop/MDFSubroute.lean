-- SPDX-License-Identifier: MIT
-- 一条外线前后的轨迹等价。交叉器只透传，不引入新的逻辑选择。
import MDFChrono
namespace MDFlow
open MDScene DirectedTRVB
variable {T C X : Type} {w : Wire T C} {ρ : T → Bool} {s : Split w X}
  {p q : Wide T C X} {xs ys : List (Mark T C X)} {i : Base T C}

inductive Arrive (next : Wide T C X → Wide T C X) (ρ : T → Bool) :
    Wide T C X → List (Mark T C X) → Prop where
  | stop : Arrive next ρ none []
  | pass {p xs} (more : WideRun next ρ (some (wideOut ρ p)) xs) :
      Arrive next ρ (some p) (p::xs)

theorem arrive_iff : WideRun s.next ρ p xs ↔ Arrive s.next ρ (s.next p) xs := by
  constructor
  · intro h
    cases h with
    | stop e => rw [e]; exact .stop
    | step e tail => rw [e]; exact .pass tail
  · intro h
    generalize e : s.next p=q at h
    cases h with
    | stop => exact .stop e
    | pass tail => exact .step e tail

theorem wide_line {zs : List (X × Bool)}
    (l : chain (fun a b => s.next a=b) p (zs.map cross) q) :
    WideRun s.next ρ p xs ↔
      ∃ tail : List (Mark T C X), xs=zs.map Sum.inr++tail ∧ Arrive s.next ρ q tail := by
  induction zs generalizing p xs with
  | nil =>
    change s.next p=q at l
    rw [arrive_iff,l]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨t,e,h⟩; rw [e]; exact h⟩
  | cons z zs ih =>
    change s.next p=cross z ∧ chain _ (cross z) (zs.map cross) q at l
    rw [arrive_iff,l.1]
    constructor
    · intro h
      cases h with
      | pass tail =>
        obtain ⟨ys,e,r⟩ := (ih (p:=cross z) l.2).mp tail
        exact ⟨ys,congrArg (List.cons (Sum.inr z)) e,r⟩
    · rintro ⟨t,rfl,g⟩
      exact .pass ((ih (p:=cross z) l.2).mpr ⟨_,rfl,g⟩)

theorem erase_via (zs : List (X × Bool)) (xs : List (Mark T C X)) :
    erase (zs.map Sum.inr++xs) = erase xs := by
  induction zs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem erase_inflate (s : Split w X) (ρ : T → Bool) (p : Base T C) (xs : List (Port T C)) :
    erase (inflate s ρ p xs)=xs := by
  induction xs generalizing p with
  | nil =>
    have h := erase_via (T:=T) (C:=C) (s.via p) []
    rw [List.append_nil] at h
    exact h
  | cons i xs ih =>
    rw [inflate,erase_via,erase,ih]

theorem Follows.subdivide {q : Base T C} {us : List (Port T C)}
    (h : Follows w ρ i us q) (finish : w q=none) (s : Split w X) :
    WideRun s.next ρ (low i) (inflate s ρ i us) := by
  induction h with
  | @done p =>
    apply (wide_line (s.line p)).mpr
    exact ⟨[],by rw [List.append_nil]; rfl,by rw [finish]; exact .stop⟩
  | @step p j xs q e _ ih =>
    apply (wide_line (s.line p)).mpr
    exact ⟨_,rfl,by rw [e]; exact .pass (ih finish)⟩

theorem Route.subdivide {us : List (Port T C)} (h : Route w ρ us) (s : Split w X) :
    WideRun s.next ρ none (widen s ρ us) := by
  obtain ⟨_,p,e⟩ := h
  exact p.subdivide e s

theorem WideRun.unsplit (h : WideRun s.next ρ (low i) xs) :
    ∃ q, Follows w ρ i (erase xs) q ∧ w q=none := by
  generalize e : erase xs=us
  induction us generalizing i xs with
  | nil =>
    obtain ⟨ys,rfl,r⟩ := (wide_line (s.line i)).mp h
    rw [erase_via] at e
    cases h' : w i with
    | none => exact ⟨i,.done,h'⟩
    | some j =>
      rw [h'] at r
      cases r with
      | pass _ => simp [erase] at e
  | cons j us ih =>
    obtain ⟨ys,rfl,r⟩ := (wide_line (s.line i)).mp h
    rw [erase_via] at e
    cases h' : w i with
    | none =>
      rw [h'] at r
      cases r with
      | stop => simp [erase] at e
    | some k =>
      rw [h'] at r
      cases r with
      | @pass _ zs route =>
        have eq := List.cons.inj e
        have j' : k=j := eq.1
        subst k
        obtain ⟨q,t,f⟩ := ih (i:=some (out ρ j)) route eq.2
        exact ⟨q,.step h' t,f⟩

#print axioms WideRun.unsplit
#print axioms Route.subdivide
end MDFlow
