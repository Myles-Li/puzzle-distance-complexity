-- SPDX-License-Identifier: MIT
import GridDual

/-!
把微块错配计数换成管号计数。首先按管的装配表重排，随后每一条管最多保留一项。
-/
namespace Grid
open TileCharge Physical
variable {k : Kit} {n : Nat} {ms : List Mark} {m : Mark} {j : Nat} {u : Post}

def flags (w : Mark → Bool) : List Mark → List Cell
  | [] => []
  | m::ms => if w m then m.lo :: flags w ms else flags w ms

theorem flags_length (w : Mark → Bool) (ms : List Mark) :
    (flags w ms).length = flaggedCount w ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [flags,flaggedCount]
    cases w m <;> simp [ih,Nat.add_comm]

theorem flags_spec (w : Mark → Bool) (ms : List Mark) (x : Cell) :
    x ∈ flags w ms ↔ ∃ m, m ∈ ms ∧ w m = true ∧ m.lo = x := by
  induction ms with
  | nil => simp [flags]
  | cons m ms ih =>
    by_cases hit : w m = true
    · rw [flags,if_pos hit,List.mem_cons,ih]
      constructor
      · rintro (eq | ⟨t,ht,wf,lo⟩)
        · exact ⟨m,by simp,hit,eq.symm⟩
        exact ⟨t,by simp [ht],wf,lo⟩
      rintro ⟨t,ht,wf,lo⟩
      rcases List.mem_cons.mp ht with rfl | tail
      · exact .inl lo.symm
      exact .inr ⟨t,tail,wf,lo⟩
    rw [flags,if_neg hit,ih]
    constructor
    · rintro ⟨t,ht,wf,lo⟩
      exact ⟨t,by simp [ht],wf,lo⟩
    rintro ⟨t,ht,wf,lo⟩
    rcases List.mem_cons.mp ht with rfl | tail
    · contradiction
    exact ⟨t,tail,wf,lo⟩

theorem flags_unique (w : Mark → Bool) (uniq : Unique (ms.map Mark.lo)) :
    Unique (flags w ms) := by
  induction ms with
  | nil => trivial
  | cons m ms ih =>
    rw [flags]
    split
    · refine ⟨?_,ih uniq.2⟩
      intro other
      obtain ⟨t,ht,_,eq⟩ := (flags_spec w ms _).mp other
      exact uniq.1 (List.mem_map.mpr ⟨t,ht,eq⟩)
    exact ih uniq.2

theorem flags_reorder (w : Mark → Bool) (ms ts : List Mark)
    (a : Unique (coverList ms)) (b : Unique (coverList ts))
    (eq : ∀ m, m ∈ ms ↔ m ∈ ts) : flaggedCount w ms = flaggedCount w ts := by
  have u := flags_unique w (head_uniqueness a)
  have v := flags_unique w (head_uniqueness b)
  have both : ∀ x, x ∈ flags w ms ↔ x ∈ flags w ts := by
    intro x
    simp only [flags_spec,eq]
  rw [← flags_length,← flags_length]
  exact Nat.le_antisymm (subset_length _ _ u (fun x => (both x).mp))
    (subset_length _ _ v (fun x => (both x).mpr))

theorem count_concat (w : Mark → Bool) (ms ts : List Mark) :
    flaggedCount w (ms ++ ts) = flaggedCount w ms + flaggedCount w ts := by
  induction ms with
  | nil => simp [flaggedCount]
  | cons m ms ih => rw [List.cons_append,flaggedCount,ih,flaggedCount,Nat.add_assoc]

theorem count_none (w : Mark → Bool) (no : ∀ x, x ∈ ms → ¬ w x = true) :
    flaggedCount w ms = 0 := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [flaggedCount,if_neg (no m (by simp))]
    exact Nat.zero_add _ |>.trans (ih (fun x hx => no x (by simp [hx])))

theorem count_one (w : Mark → Bool) (uniq : Unique (coverList ms)) (mem : m ∈ ms)
    (hit : w m = true) (one : ∀ x, x ∈ ms → w x = true → x = m) :
    flaggedCount w ms = 1 := by
  have u := flags_unique w (head_uniqueness uniq)
  have member : m.lo ∈ flags w ms := (flags_spec _ _ _).mpr ⟨m,mem,hit,rfl⟩
  have sub : ∀ y, y ∈ flags w ms → y ∈ [m.lo] := by
    intro y hy
    obtain ⟨t,ht,yes,rfl⟩ := (flags_spec _ _ _).mp hy
    rw [one t ht yes]
    simp
  rw [← flags_length]
  have lo := subset_length [m.lo] _ (by simp [Unique]) (by simpa using member)
  have hi := subset_length _ _ u sub
  simpa using Nat.le_antisymm hi lo

#print axioms flags_reorder
#print axioms count_one
end Grid
