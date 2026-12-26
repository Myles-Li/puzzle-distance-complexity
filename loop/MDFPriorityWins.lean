-- SPDX-License-Identifier: MIT
-- 若任一候选处在要求的时段，则选中者也在该时段。并列的情形只决定选哪一项。
import MDFPriorityFixed
namespace MDFlow.Priority
open Port DirectedTRVB
variable {V C : Type} (S : Schema V C) (ρ : Gate V C → Bool)

def phase (s : Selector C) (i : Bool) :=
  vars ρ (S.atSite s.1 (point (which ρ s) s i))

variable [DecidableEq V] [DecidableEq C]

theorem live (s : Selector C) (i : Bool) :
    slot s i∈S.track ρ (phase S ρ s i) := by
  let x := S.atSite s.1 (point (which ρ s) s i)
  have e := S.visits ρ (phase S ρ s i)
  have a : tap (.inl x) (ρ (.inl x))∈S.track ρ (phase S ρ s i) :=
    e.keep (S.mem_staff.mpr ⟨x,rfl⟩)
  have b := (e.opened a).2 _ (origin_at S (which ρ s) s i)
  obtain ⟨c,k⟩ := s
  cases k with
  | false => exact b
  | true =>
    cases i with
    | true => exact b
    | false =>
      change tap (T:=Gate V C) (C:=C) (.inr (c,false)) (ρ (.inr (c,false)))∈_ at b
      apply (e.opened b).2
      exact (S.tap_code _ (.inr (c,true)) false).mpr rfl

theorem early {x y : Event V C} (a : x∈S.track ρ false) (b : y∈S.track ρ true) :
    Before x y (S.word ρ) := by
  rw [S.word_split]
  exact Before.join (mem_plus.mpr (.inl a)) b

theorem victory (h : Forced S ρ) (s : Selector C) (i : Bool)
    (ok : phase S ρ s i=S.neg s.1) :
    phase S ρ s (pick ρ s)=S.neg s.1 := by
  by_cases d : i=pick ρ s
  · rw [←d,ok]
  have f := h s i d
  have a := live S ρ s i
  have b := live S ρ s (pick ρ s)
  have t := (S.route ρ).clean
  rw [ok] at a
  cases u : S.neg s.1 <;> cases k : phase S ρ s (pick ρ s)
  · rfl
  · rw [u] at f a
    rw [k] at b
    exact False.elim ((early S ρ a b).asymm t f)
  · rw [u] at f a
    rw [k] at b
    exact False.elim ((early S ρ b a).asymm t f)
  · rfl

theorem moment (c : C) :
    phase S ρ (c,true) (pick ρ (c,true))=S.whenAt ρ c := by
  dsimp [phase,point,which,pick,vars,Schema.whenAt,Schema.selected,Schema.first]
  cases ρ (.inr (c,true)) <;> rfl

theorem wins (h : Forced S ρ) (c : C) (p : Place) (w : vars ρ (S.atSite c p)=S.neg c) :
    S.whenAt ρ c=S.neg c := by
  rw [←moment]
  cases p with
  | a => exact victory S ρ h (c,true) false (victory S ρ h (c,false) false w)
  | b => exact victory S ρ h (c,true) false (victory S ρ h (c,false) true w)
  | c => exact victory S ρ h (c,true) true w

#print axioms wins
end MDFlow.Priority
