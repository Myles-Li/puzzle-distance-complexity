-- SPDX-License-Identifier: MIT
-- 宽字与原字互逆。无需对交叉点两条通道的相对访问时刻另作假设。
import MDFSubroute
namespace MDFlow
open MDScene DirectedTRVB
variable {T C X : Type} {w : Wire T C} {ρ : T → Bool} {s : Split w X}
  {N : Net T C} {xs : List (Port T C)} {ys : List (Mark T C X)}

theorem first_via (s : Split w X) (ρ : T → Bool) (p : Base T C)
    (xs : List (Port T C)) {z : X × Bool} (m : z∈s.via p) :
    Sum.inr z∈inflate s ρ p xs := by
  have h : (Sum.inr z : Mark T C X) ∈ (s.via p).map Sum.inr := List.mem_map.mpr ⟨z,m,rfl⟩
  cases xs with
  | nil => exact h
  | cons i tail => exact mem_plus.mpr (Or.inl h)

theorem other_via (s : Split w X) (ρ : T → Bool) (p : Base T C)
    {i : Port T C} (m : i∈xs) {z : X × Bool} (t : z∈s.via (some (out ρ i))) :
    Sum.inr z∈inflate s ρ p xs := by
  induction xs generalizing p with
  | nil => contradiction
  | cons j xs ih =>
    rw [inflate]
    apply mem_plus.mpr
    refine Or.inr (List.mem_cons_of_mem _ ?_)
    rcases List.mem_cons.mp m with e|h
    · subst j
      exact first_via _ _ _ _ t
    · exact ih _ h

theorem widen_all (s : Split w X) (ρ : T → Bool) (h : ∀ i, i∈xs)
    (p : Mark T C X) : p∈widen s ρ xs := by
  cases p with
  | inl i =>
    apply erase_mem.mp
    rw [widen,erase_inflate]
    exact h i
  | inr z =>
    obtain ⟨i,m⟩ := s.cover z
    cases i with
    | none => exact first_via _ _ _ _ m
    | some i =>
      apply other_via s ρ none (h (out ρ i))
      rw [out_twice]; exact m

theorem Valid.widen (h : Valid N ρ xs) (s : Split N.wire X) :
    WideValid s ρ (MDFlow.widen s ρ xs) := by
  have run := h.route.subdivide s
  refine ⟨run,run.fresh,widen_all s ρ h.every,?_,?_⟩
  · intro t
    apply erase_before.mp
    rw [MDFlow.widen,erase_inflate]
    exact h.call t
  · intro c
    apply erase_before.mp
    rw [MDFlow.widen,erase_inflate]
    exact h.test c

theorem WideValid.erase {s : Split N.wire X} (h : WideValid s ρ ys) :
    Valid N ρ (MDFlow.erase ys) := by
  refine ⟨WideRun.unsplit (i:=none) h.route,erase_apart h.clean,?_,?_,?_⟩
  · exact fun i => erase_mem.mpr (h.every _)
  · exact fun t => erase_before.mpr (h.call t)
  · exact fun c => erase_before.mpr (h.test c)

theorem WideValid.rebuild {s : Split N.wire X} (h : WideValid s ρ ys) :
    widen s ρ (MDFlow.erase ys) = ys :=
  (h.erase.widen s).route.unique h.route

theorem subdivision (N : Net T C) (s : Split N.wire X) (b : Bool) :
    Possible N b ↔ WidePossible s N.guard b := by
  constructor
  · rintro ⟨ρ,xs,h,f⟩
    exact ⟨ρ,_,h.widen s,f⟩
  · rintro ⟨ρ,ys,h,f⟩
    exact ⟨ρ,_,h.erase,f⟩

#print axioms Valid.widen
#print axioms WideValid.erase
#print axioms WideValid.rebuild
#print axioms subdivision
end MDFlow
