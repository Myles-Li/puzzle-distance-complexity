-- SPDX-License-Identifier: MIT
-- 一次选中调用会在同一展开区间内访问其全部宿主，且返回必晚于进入。
import MDFExpand
namespace MDFlow
open MDScene DirectedTRVB Port
variable {T C : Type} {ρ : T → Bool} {D : Program T C}
  {raw word : List (Port T C)} {t : T} {p q : Base T C} {w : Wire T C}

theorem Follows.later (h : Follows w ρ p word q) {i : Port T C} (m : i∈word) :
    ∃ ys, Follows w ρ (some (out ρ i)) ys q ∧ ys.length<word.length := by
  induction h with
  | done => contradiction
  | @step p j xs q _ tail ih =>
    rcases List.mem_cons.mp m with e|m
    · subst j; exact ⟨xs,tail,Nat.lt_succ_self _⟩
    obtain ⟨ys,r,l⟩ := ih m
    exact ⟨ys,r,Nat.lt.step l⟩

theorem Follows.clean (h : Follows w ρ p word q) (endp : w q=none) : Apart word := by
  induction h with
  | done => trivial
  | @step _ i xs q _ tail ih =>
    refine ⟨?_,ih endp⟩
    intro m
    obtain ⟨ys,f,l⟩ := tail.later m
    have z : ys=xs := f.unique tail endp endp
    rw [z] at l
    exact Nat.lt_irrefl _ l

theorem Route.clean (h : Route w ρ word) : Apart word := by
  obtain ⟨_,r,f⟩ := h
  exact r.clean f

theorem Expansion.keep (e : Expansion D ρ raw word) {i : Port T C} (h : i∈raw) : i∈word := by
  induction e with
  | nil => contradiction
  | quiet _ _ ih =>
    exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right ih)
  | take _ _ _ ih =>
    rcases List.mem_cons.mp h with e|m
    · exact List.mem_cons.mpr (Or.inl e)
    exact List.mem_cons_of_mem _ (mem_plus.mpr (Or.inr (List.mem_cons_of_mem _ (ih m))))

theorem Expansion.opened (e : Expansion D ρ raw word) (h : tap t (ρ t)∈word) :
    Before (tap t (ρ t)) (back t) word ∧ ∀ i, i∈D.code (some t) → i∈word := by
  induction e with
  | nil => contradiction
  | @quiet i _ word eq _ ih =>
    rcases List.mem_cons.mp h with f|m
    · subst i
      simp [out] at eq
    have g := ih m
    exact ⟨before_cons.mpr (Or.inr g.1),fun p l => List.mem_cons_of_mem _ (g.2 p l)⟩
  | @take u child _ word body _ sub tail =>
    rcases List.mem_cons.mp h with f|m
    · have q := (tap.inj f).1
      subst u
      refine ⟨before_cons.mpr (Or.inl ⟨rfl,mem_plus.mpr
        (Or.inr (List.mem_cons_self _ _))⟩),?_⟩
      exact fun p l => List.mem_cons_of_mem _
        (mem_plus.mpr (Or.inl (body.keep l)))
    rcases mem_plus.mp m with a|b
    · have g := sub a
      exact ⟨before_cons.mpr (Or.inr (g.1.right _)),fun p l =>
        List.mem_cons_of_mem _ (mem_plus.mpr (Or.inl (g.2 p l)))⟩
    rcases List.mem_cons.mp b with ne|b
    · contradiction
    have g := tail b
    exact ⟨before_cons.mpr (Or.inr ((before_cons.mpr (Or.inr g.1)).left _)),fun p l =>
      List.mem_cons_of_mem _ (mem_plus.mpr (Or.inr (List.mem_cons_of_mem _ (g.2 p l))))⟩

#print axioms Expansion.opened
#print axioms Route.clean
end MDFlow
