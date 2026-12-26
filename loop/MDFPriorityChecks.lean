-- SPDX-License-Identifier: MIT
-- 检查所选候选和未选候选的两只时序门，分别确认自动相容和严格顺序。
import MDFPriorityOrder
namespace MDFlow.Priority
open MDScene Port DirectedTRVB
variable {V C : Type} (S : Schema V C) (ρ : Gate V C → Bool)
variable (s : Selector C) (i : Bool)

def pick := ρ (.inr s)
def slot (s : Selector C) (i : Bool) : Event V C := .tap (.inr s) i

def prefers {A : Type} (b : Bool) (x y : A) (xs : List A) :=
  if b then Before y x xs else Before x y xs

theorem common :
    mark s i (S.neg s.1)∈later S (out ρ (slot s (pick ρ s))) := by
  cases i <;> simp [out,slot,pick,later]

theorem active_pos (h : S.neg s.1=false) :
    mark s (pick ρ s) true∈piece S ρ (back (.inr s)) := by
  apply post_mem
  simp [out,pick,later,h]

theorem inactive_pos (h : S.neg s.1=false) (m : i≠pick ρ s) :
    mark s i true∈piece S ρ (slot s i) := by
  apply post_mem
  have d : ρ (.inr s)≠i := Ne.symm m
  simp [out,slot,later,h,d]

theorem neg_in (h : S.neg s.1=true) :
    mark s i false∈prior S (slot s i) := by simp [slot,prior,h]

variable [DecidableEq V] [DecidableEq C]

def Checks := Before (mark s i false) (mark s i true) (word S ρ)
def Forced := ∀ t b,b≠pick ρ t →
    prefers (S.neg t.1) (slot t (pick ρ t)) (slot t b) (S.word ρ)

theorem active : Checks S ρ s (pick ρ s) := by
  have g := common S ρ s (pick ρ s)
  cases h : S.neg s.1 with
  | false =>
    rw [h] at g
    exact grow (S.ordered ρ (.inr s)) (post_mem S ρ g) (active_pos S ρ s h)
  | true =>
    rw [h] at g
    apply inside (f:=piece S ρ) (S.all_ports ρ (slot s (pick ρ s)))
    exact Before.join (mem_plus.mpr (.inl (neg_in S s _ h))) g

theorem inactive (m : i≠pick ρ s) : Checks S ρ s i ↔
    prefers (S.neg s.1) (slot s (pick ρ s)) (slot s i) (S.word ρ) := by
  have d : slot (V:=V) s i≠slot s (pick ρ s) := by
    intro e
    exact m (Port.tap.inj e).2
  have g := common S ρ s i
  cases h : S.neg s.1 with
  | false =>
    rw [h] at g
    exact order S ρ (Ne.symm d) (post_mem S ρ g) (inactive_pos S ρ s i h m)
  | true =>
    rw [h] at g
    exact order S ρ d (pre_mem S ρ (neg_in S s i h)) (post_mem S ρ g)

theorem checks : (∀ s i,Checks S ρ s i) ↔ Forced S ρ := by
  constructor
  · exact fun h t b d => (inactive S ρ t b d).mp (h t b)
  · intro h t b
    by_cases m : b=pick ρ t
    · rw [m]; exact active S ρ t
    exact (inactive S ρ t b m).mpr (h t b m)

#print axioms checks
end MDFlow.Priority
