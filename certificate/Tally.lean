-- SPDX-License-Identifier: MIT
-- 将基材中实际存在的方块与计费侧的块表对齐。顺序可变，但不允许重复任何一个方块。
import WholeBoard

namespace Upper.Network
open TileCharge Units

def Lists (s : Net) (ms : List Mark) := ∀ m, Unit.box m ∈ s ↔ m ∈ ms

def Fresh : List Mark → Prop
  | [] => True
  | m :: ms => m ∉ ms ∧ Fresh ms

theorem in_labels {m : Mark} {ms : List Mark} (h : m ∈ ms) :
    m.a ∈ coverList ms := by
  induction ms with
  | nil => simp at h
  | cons b ms ih =>
    rw [coverList,mem_cat]
    cases List.mem_cons.mp h with
    | inl eq =>
      subst b
      exact .inl (by simp [Mark.labels])
    | inr p => exact .inr (ih p)

theorem fresh_of_unique {ms : List Mark} (h : Unique (coverList ms)) : Fresh ms := by
  induction ms with
  | nil => trivial
  | cons m ms ih =>
    have no : m.a ∉ m.b :: m.d :: m.g :: coverList ms := h.1
    refine ⟨fun bad => no ?_,ih h.2.2.2.2⟩
    have mem := in_labels bad
    simp [mem]

theorem fresh_root {m : Mark} {ms : List Mark} (h : Unique (m.support ++ coverList ms)) :
    Fresh (m::ms) := by
  have no : m.a ∉ m.b :: m.d :: coverList ms := h.1
  exact ⟨fun bad => no (by have mem := in_labels bad; simp [mem]),fresh_of_unique h.2.2.2⟩

def score (f : Mark → Bool) : Unit → Nat
  | .dot _ => 0
  | .box m => if f m then 1 else 0

variable {s : Net} {ms : List Mark}

theorem tally (f : Mark → Bool) (pack : Units.Packed s) (fresh : Fresh ms) (list : Lists s ms) :
    total Unit.boxes s = ms.length ∧ total (score f) s = flaggedCount f ms := by
  induction ms generalizing s with
  | nil =>
    induction s with
    | nil => exact ⟨rfl,rfl⟩
    | cons a s ih =>
      cases a with
      | box m =>
        have h := (list m).mp (by simp)
        contradiction
      | dot p =>
        have sub : Lists s [] := by intro m; simpa using list m
        have result := ih pack.2 sub
        simp [total,Unit.boxes,score,result.1,result.2,flaggedCount]
  | cons m ms ih =>
    obtain ⟨t,packed,dis,sel,cnt,_⟩ :=
      Units.select pack ((list _).mpr (List.mem_cons.mpr (.inl (rfl : m = m))))
    have absent : Unit.box m ∉ t :=
      fun h => dis _ (Unit.box m).gate_in ⟨_,h,(Unit.box m).gate_in⟩
    have sub : Lists t ms := by
      intro k
      have both := list k
      rw [sel,List.mem_cons] at both
      by_cases eq : k = m
      · subst k
        exact ⟨fun h => False.elim (absent h),fun h => False.elim (fresh.1 h)⟩
      · simpa [eq] using both
    obtain ⟨boxes,flags⟩ := ih packed fresh.2 sub
    rw [cnt,cnt,boxes,flags,List.length_cons,flaggedCount]
    exact ⟨Nat.add_comm _ _,rfl⟩

theorem ignored (f : Mark → Bool) (quiet : ∀ m, Unit.box m ∈ s → f m = false) :
    total (score f) s = 0 := by
  induction s with
  | nil => rfl
  | cons u s ih =>
    have r := ih (fun m hm => quiet m (List.mem_cons.mpr (.inr hm)))
    cases u with
    | dot p => rw [total,r]; rfl
    | box m => simp [total,r,score,quiet m (by simp)]

-- 按实际材料产生错门付费，允许对整条半管转置。
inductive Compensated : (Mark → Bool) → Net → Prop where
  | plain {f : Mark → Bool} {s : Net} :
      (∀ u ∈ s, ∃ m, u = Unit.box m ∧ f m = false) → Compensated f s
  | center {f : Mark → Bool} {o : Cell} {b z : Bool} :
      (∀ i, f (Diagonal.leaf o i) = false) →
      f (Diagonal.bridge o z) = decide (b ≠ z) → Compensated f (Diagonal.center o b z)
  | cat {f : Mark → Bool} {l r : Net} :
      Compensated f l → Compensated f r → Compensated f (l ++ r)
  | mirror {f : Mark → Bool} {s : Net} (i : Bool) :
      Compensated (fun m => f (Corner.flipMark i m)) s → Compensated f (Corner.mirror i s)

theorem score_flip (f : Mark → Bool) (i : Bool) (s : Net) :
    total (score f) (Corner.mirror i s) =
      total (score (fun m => f (Corner.flipMark i m))) s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change score f (Corner.flipUnit i a) + total (score f) (Corner.mirror i s) = _
    rw [ih,total]
    cases a <;> rfl

theorem Compensated.tally {f : Mark → Bool} (h : Compensated f s) :
    total Unit.dots s = total (score f) s := by
  induction h with
  | @plain f s all =>
    induction s with
    | nil => rfl
    | cons a s ih =>
      obtain ⟨m,rfl,quiet⟩ := all a (by simp)
      rw [total,total,ih (fun u hu => all _ (List.mem_cons.mpr (.inr hu)))]
      simp [score,quiet,Unit.dots]
  | @center f o b z quiet fee =>
    rw [(Diagonal.costs _ _ _).2]
    cases b <;> cases z <;> simp [Diagonal.center,Diagonal.price,Diagonal.extra,total,score,quiet,fee]
  | cat _ _ a b => rw [total_cat,total_cat,a,b]
  | mirror i _ ih => rw [(Corner.flip_counts _ _).2,score_flip,ih]

theorem Compensated.loop {f : Mark → Bool} {hs : List Pipe.Hop}
    (none : ∀ e ∈ hs, f e.m = false) : Compensated f (Pipe.net hs) := by
  apply Compensated.plain
  intro u hu
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
  exact ⟨e.m,rfl,none e he⟩

-- 与下界的二选一门计数完全相同。选端 b 为 z 时，指定位的交口恰被选中。
theorem Compensated.twin {m : Physical.Switches} {vs : List Nat}
    {a : Diagonal.Halves} {hs : Bool → List Pipe.Hop} {b z : Bool}
    (main : ∀ k, ∀ e ∈ hs k, m.active e.m = false)
    (side : ∀ k, m.active (Diagonal.leaf a.o k) = false)
    (live : m.active (Diagonal.bridge a.o z) = true)
    (matchup : m.want (Diagonal.bridge a.o z) ∈ vs ↔ b = z) :
    Compensated (m.miss vs) (a.build hs b z) := by
  rw [Diagonal.Halves.build]
  apply Compensated.cat
  · apply Compensated.cat
    · exact Compensated.loop (fun e he => by simp [Physical.Switches.miss,main false e he])
    · exact Compensated.loop (fun e he => by simp [Physical.Switches.miss,main true e he])
  · apply Compensated.center
    · intro j
      simp [Physical.Switches.miss,side]
    · simp [Physical.Switches.miss,live,matchup]

#print axioms tally
#print axioms Compensated.tally
#print axioms Compensated.twin
end Upper.Network
