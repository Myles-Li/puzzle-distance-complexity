-- SPDX-License-Identifier: MIT
-- 新网合法恰当且仅当旧网合法，并且两个选择门各自服从规定的先后。
import MDFPriorityChecks
namespace MDFlow.Priority
open MDScene Port DirectedTRVB
variable {V C : Type} (S : Schema V C) (ρ : Gate V C → Bool)
variable [DecidableEq V] [DecidableEq C]

theorem valid :
    Valid (net S) ρ (word S ρ) ↔ Valid S.net ρ (S.word ρ) ∧ Forced S ρ := by
  constructor
  · intro h
    refine ⟨(S.word_valid ρ).mpr ?_,(checks S ρ).mp (fun s i => h.test (.inr (s,i)))⟩
    intro c
    apply (S.timed ρ c).mp
    exact (order S ρ (by simp) (present S ρ (clock c false))
      (present S ρ (clock c true))).mp (h.test (.inl c))
  · rintro ⟨a,b⟩
    have m := (checks S ρ).mpr b
    refine ⟨route S ρ,(route S ρ).clean,?_,?_,?_⟩
    · intro i
      cases i with
      | tap t z => exact contains S ρ (present S ρ (tap t z))
      | back t => exact contains S ρ (present S ρ (back t))
      | clock c z =>
        rcases c with c|⟨s,i⟩
        · exact contains S ρ (present S ρ (clock c z))
        · cases z
          · exact Before.first (m s i)
          · exact Before.second (m s i)
    · exact fun t => grow (a.call t) (present S ρ (tap t (ρ t))) (present S ρ (back t))
    · rintro (c|⟨s,i⟩)
      · exact grow (a.test c) (present S ρ (clock c false)) (present S ρ (clock c true))
      · exact m s i

theorem unique {xs : List (New V C)} (h : Valid (net S) ρ xs) :
    xs=word S ρ := h.route.unique (route S ρ)

#print axioms valid
end MDFlow.Priority
