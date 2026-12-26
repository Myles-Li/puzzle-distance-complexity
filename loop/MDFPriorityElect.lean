-- SPDX-License-Identifier: MIT
-- 第一次比较 A0 和 A1，第二次以选中者为 B0 的位置比较 B0 和 B1。
import MDFPriorityAnchor
namespace MDFlow.Priority
open Port DirectedTRVB

def ahead {A : Type} [DecidableEq A] (x y : A) : List A → Bool
  | [] => false
  | i::xs => (decide (i=x) && decide (y∈xs)) || ahead x y xs

theorem ahead_ok {A : Type} [DecidableEq A] (x y : A) (xs : List A) :
    ahead x y xs=true ↔ Before x y xs := by
  induction xs with
  | nil =>
    constructor
    · intro a; contradiction
    · intro h; have u := h.first; contradiction
  | cons i xs ih => simp [ahead,before_cons,ih,Bool.or_eq_true]

variable {V C : Type} (S : Schema V C) [DecidableEq V] [DecidableEq C]
variable (ρ : Gate V C → Bool)

def elect (v : V → Bool) (s : Selector C) (a : Bool) :=
  let x := origin a s false
  let y := origin a s true
  if S.neg s.1 then !ahead y x (spine S v) else !ahead x y (spine S v)

theorem prefers_zero (s : Selector C) :
    elect S (vars ρ) s (which ρ s)=false ↔
      prefers (S.neg s.1) (slot s false) (slot s true) (S.word ρ) := by
  cases h : S.neg s.1 with
  | false =>
    simp [elect,h,prefers,ahead_ok]
    exact (slot_order S ρ s (by decide : false≠true)).symm
  | true =>
    simp [elect,h,prefers,ahead_ok]
    exact (slot_order S ρ s (by decide : true≠false)).symm

theorem prefers_one (s : Selector C) :
    elect S (vars ρ) s (which ρ s)=true ↔
      prefers (S.neg s.1) (slot s true) (slot s false) (S.word ρ) := by
  have m := Priority.compare (S.all_ports ρ (slot s false))
    (S.all_ports ρ (slot s true)) (by simp [slot])
  have d := (S.route ρ).clean
  have z := prefers_zero S ρ s
  constructor
  · intro a
    have u := (not_congr z).mp (by simp [a])
    cases h : S.neg s.1
    · exact m.resolve_left (by simpa [prefers,h] using u)
    · exact m.resolve_right (by simpa [prefers,h] using u)
  · intro b
    cases h : elect S (vars ρ) s (which ρ s)
    · have a := z.mp h
      cases w : S.neg s.1 <;> simp [prefers,w] at a b <;> exact False.elim (a.asymm d b)
    · rfl

theorem elect_ok : Forced S ρ ↔
    ∀ s,pick ρ s=elect S (vars ρ) s (which ρ s) := by
  constructor
  · intro h s
    cases u : pick ρ s with
    | false =>
      have a := h s true (by simp [u])
      rw [u] at a
      exact ((prefers_zero S ρ s).mpr a).symm
    | true =>
      have a := h s false (by simp [u])
      rw [u] at a
      exact ((prefers_one S ρ s).mpr a).symm
  · intro h s i d
    have k := h s
    cases b : pick ρ s <;> rw [b] at k d <;> cases i
    · contradiction
    · exact (prefers_zero S ρ s).mp k.symm
    · exact (prefers_one S ρ s).mp k.symm
    · contradiction

#print axioms elect_ok
end MDFlow.Priority
