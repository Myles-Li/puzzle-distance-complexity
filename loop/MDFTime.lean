-- SPDX-License-Identifier: MIT
-- 选中第几处文字，就在哪一变量的调用时段内完成测试。
import MDFDepth
namespace MDFlow.Schema
open DirectedTRVB Port
variable {V C : Type}

def first (ρ : Gate V C → Bool) (c : C) : Place :=
  if ρ (.inr (c,false)) then .b else .a

def selected (ρ : Gate V C → Bool) (c : C) : Place :=
  if ρ (.inr (c,true)) then .c else first ρ c

variable (S : Schema V C) (ρ : Gate V C → Bool)
def whenAt (c : C) : Bool := ρ (.inl (S.atSite c (selected ρ c)))
variable [DecidableEq V] [DecidableEq C]

theorem on_time (c : C) : clock c (S.neg c)∈S.track ρ (S.whenAt ρ c) := by
  have e := S.visits ρ (S.whenAt ρ c)
  let v := S.atSite c (selected ρ c)
  have h : tap (.inl v) (ρ (.inl v)) ∈ S.track ρ (S.whenAt ρ c) :=
    e.keep (S.mem_staff.mpr ⟨v,rfl⟩)
  have j := (e.opened h).2
  have f : tap (.inr (c,true)) (ρ (.inr (c,true))) ∈ S.track ρ (S.whenAt ρ c) := by
    cases b : ρ (.inr (c,true)) with
    | true =>
      apply j
      rw [S.tap_code]
      simp [home,v,selected,b]
    | false =>
      have g : tap (.inr (c,false)) (ρ (.inr (c,false))) ∈ S.track ρ (S.whenAt ρ c) := by
        apply j
        rw [S.tap_code]
        simp [home,v,selected,first,b]
      apply (e.opened g).2
      rw [S.tap_code]
      rfl
  apply (e.opened f).2
  rw [S.clock_code]
  simp [home]

theorem all_taps (t : Gate V C) (b : Bool) : tap t b∈S.word ρ := by
  have e := S.whole ρ
  have v : ∀ u : V, ∀ i, tap (.inl u) i∈S.word ρ := by
    intro u i
    apply e.keep
    cases i <;> simp [root,mem_plus,S.mem_staff]
  have f : ∀ c i, tap (.inr (c,false)) i ∈ S.word ρ := by
    intro c i
    let u := S.atSite c (if i then .b else .a)
    apply (e.opened (v u (ρ (.inl u)))).2
    rw [S.tap_code]
    rfl
  cases t with
  | inl u => exact v u b
  | inr q =>
    obtain ⟨c,z⟩ := q
    cases z with
    | false => exact f c b
    | true =>
      cases b with
      | true =>
        let u := S.atSite c .c
        apply (e.opened (v u (ρ (.inl u)))).2
        rw [S.tap_code]
        rfl
      | false =>
        apply (e.opened (f c (ρ (.inr (c,false))))).2
        rw [S.tap_code]
        rfl

theorem ordered (t : Gate V C) : Before (tap t (ρ t)) (back t) (S.word ρ) :=
  ((S.whole ρ).opened (S.all_taps ρ t (ρ t))).1

theorem all_ports (p : Event V C) : p∈S.word ρ := by
  cases p with
  | tap t b => exact S.all_taps ρ t b
  | back t => exact (S.ordered ρ t).second
  | clock c b =>
    by_cases h : S.neg c=b
    · subst b
      apply ((S.whole ρ).opened (S.all_taps ρ (.inr (c,true)) (ρ (.inr (c,true))))).2
      rw [S.clock_code]
      simp [home]
    · apply (S.whole ρ).keep
      apply mem_plus.mpr
      refine Or.inl (mem_plus.mpr (Or.inr (S.mem_mid.mpr ⟨c,?_⟩)))
      cases g : S.neg c <;> cases b <;> simp_all

#print axioms on_time
#print axioms all_ports
end MDFlow.Schema
