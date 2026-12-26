-- SPDX-License-Identifier: MIT
-- B0 在被选中的 A 候选之内。它和 B1 的相对次序等于该 A 候选和 B1 的次序。
import MDFPrioritySpine
namespace MDFlow.Priority
open MDScene Port DirectedTRVB
variable {V C : Type}

def origin (a : Bool) (s : Selector C) (i : Bool) : Event V C :=
  if s.2 && !i then slot (s.1,false) a else slot s i

def point (a : Bool) (s : Selector C) (i : Bool) : Place :=
  if s.2 then
    if i then .c else if a then .b else .a
  else if i then .b else .a

theorem origin_ne (a : Bool) (s : Selector C) {i j : Bool} (h : i≠j) :
    origin (V:=V) a s i≠origin a s j := by
  obtain ⟨c,b⟩ := s
  cases b <;> cases i <;> cases j <;> simp [origin,slot] at h ⊢

variable (S : Schema V C) (ρ : Gate V C → Bool) [DecidableEq V] [DecidableEq C]

theorem origin_at (a : Bool) (s : Selector C) (i : Bool) :
    origin a s i ∈ S.program.code (some (.inl (S.atSite s.1 (point a s i)))) := by
  obtain ⟨c,b⟩ := s
  cases b <;> cases i <;> simp [origin,slot,point,S.tap_code,Schema.home]

theorem spine_has (v : V → Bool) (a : Bool) (s : Selector C) (i : Bool) :
    origin a s i ∈ spine S v := by
  let x := S.atSite s.1 (point a s i)
  have g : tap (.inl x) (v x)∈S.root := by
    cases v x <;> simp [Schema.root,mem_plus,S.mem_staff]
  apply mem_gather.mpr
  refine ⟨_,g,?_⟩
  simp only [rootPart,chunk,core,if_pos rfl,if_true,List.mem_cons,mem_plus]
  exact .inr (.inl (origin_at S a s i))

def which (s : Selector C) := pick ρ (s.1,false)

theorem child_slot (s : Selector C) (i : Bool) : slot s i∈child S ρ (slot s i) := by
  by_cases h : ρ (.inr s)=i <;> simp [slot,child,chunk,h]

theorem slot_in (s : Selector C) (i : Bool) :
    slot s i∈child S ρ (origin (which ρ s) s i) := by
  obtain ⟨c,b⟩ := s
  cases b with
  | false => exact child_slot S ρ _ _
  | true =>
    cases i with
    | true => exact child_slot S ρ _ _
    | false =>
      have m : tap (.inr (c,true)) false∈S.program.code (some (.inr (c,false))) :=
        (S.tap_code _ (.inr (c,true)) false).mpr rfl
      have u := ((S.first_depth c).run ρ).keep m
      simp only [origin,which,pick,slot,child,chunk,Bool.not_false,Bool.true_and,
        if_true,if_pos rfl,List.mem_cons,mem_plus]
      exact .inr (.inl u)

theorem slot_order (s : Selector C) {i j : Bool} (h : i≠j) :
    Before (slot s i) (slot s j) (S.word ρ) ↔
    Before (origin (which ρ s) s i) (origin (which ρ s) s j) (spine S (vars ρ)) := by
  have a := (S.route ρ).clean
  rw [←rebuild S ρ] at a ⊢
  exact reflect a (spine_has S _ _ _ _) (spine_has S _ _ _ _)
    (origin_ne _ _ h) (slot_in S ρ s i) (slot_in S ρ s j)

#print axioms slot_order
end MDFlow.Priority
