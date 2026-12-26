-- SPDX-License-Identifier: MIT
-- 紧轨迹与二部图独立集双射。空集给出已知最优模式。
import MDFBipExpand
namespace MDFlow.Bip
open DirectedTRVB Port
variable {L R E : Type} [DecidableEq L] [DecidableEq R] [DecidableEq E]
  (G : Graph L R E) (ρ : Tap L R → Bool)

theorem left_in {b : Bool} {p : Event L R E} (m : p∈ls G ρ b) : p∈turn G ρ b := by
  rw [split]
  exact mem_plus.mpr (Or.inr (mem_plus.mpr (Or.inl m)))

theorem right_in {b : Bool} {p : Event L R E} (m : p∈rs G ρ b) : p∈turn G ρ b := by
  rw [split]
  exact mem_plus.mpr (Or.inr (mem_plus.mpr (Or.inr m)))

theorem same {b : Bool} {p q : Event L R E} (m : p∈ls G ρ b) (n : q∈rs G ρ b) :
    Before p q (turn G ρ b) := by
  rw [split]
  exact (Before.join m n).left _

theorem clock_ok (e : E) :
    Before (clock e false) (clock e true) (word G ρ) ↔
    (read ρ).1 (G.fst e)=false ∨ (read ρ).2 (G.snd e)=false := by
  have a := left_test G ρ e
  have b := right_test G ρ e
  have d := (route G ρ).clean
  rw [cut] at d ⊢
  unfold read
  simp only
  cases l : ρ (some (.inl (G.fst e))) <;> cases r : ρ (some (.inr (G.snd e))) <;>
    rw [l] at a <;> rw [r] at b
  · exact ⟨fun _ => .inl rfl,fun _ => (same G ρ a b).right _⟩
  · exact ⟨fun _ => .inl rfl,fun _ => Before.join (left_in G ρ a) (right_in G ρ b)⟩
  · have w := (Before.join (right_in G ρ b) (left_in G ρ a)).asymm d
    exact ⟨fun h => False.elim (w h),fun h => by simp at h⟩
  exact ⟨fun _ => .inr rfl,fun _ => (same G ρ a b).left _⟩

theorem criterion : Valid (net G) ρ (word G ρ) ↔ IsSet G (read ρ) := by
  refine ⟨fun h e => (clock_ok G ρ e).mp (h.test e),fun h => ?_⟩
  exact ⟨route G ρ,(route G ρ).clean,every G ρ,opened G ρ,
    fun e => (clock_ok G ρ e).mpr (h e)⟩

theorem forward {s : Set L R} (h : IsSet G s) :
    Valid (net G) (modes s) (word G (modes s)) ∧ modes s (net G).guard=false := by
  refine ⟨(criterion G _).mpr ?_,rfl⟩
  rw [read_modes]
  exact h

theorem backward {xs : List (Event L R E)} (h : Valid (net G) ρ xs) : IsSet G (read ρ) := by
  have w := h.route.unique (route G ρ)
  subst xs
  exact (criterion G ρ).mp h

theorem recover {xs : List (Event L R E)} (h : Valid (net G) ρ xs)
    (g : ρ (net G).guard=false) :
    IsSet G (read ρ) ∧ modes (read ρ)=ρ ∧ word G (modes (read ρ))=xs := by
  have u := modes_read ρ g
  exact ⟨backward G ρ h,u,by rw [u]; exact (h.route.unique (route G ρ)).symm⟩

theorem known : Valid (net G) (modes empty) (word G (modes empty)) ∧
    modes empty (net G).guard=false := forward G (empty_set G)

theorem size : (net G).taps.seq.length=G.left.seq.length+G.right.seq.length+1 ∧
    (net G).clocks.seq.length=G.edges.seq.length := by
  change (taps G).seq.length=_ ∧ _
  exact ⟨by rw [taps,optional_size,union_size],rfl⟩

#print axioms forward
#print axioms recover
#print axioms known
#print axioms size
end MDFlow.Bip
