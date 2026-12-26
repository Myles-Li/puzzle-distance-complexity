-- SPDX-License-Identifier: MIT
import GridResult

/-!
按管扫描材料表，提取所有微块。证明扫描后的格位不重叠、所属管正确且不因单格增删而改变。
-/
namespace Grid
open TileCharge Physical
variable {k : Kit} {n j : Nat} {m : Mark} {x : Cell} {ms ts : List Mark} {s : Parts}

theorem lower_left (m : Mark) : m.lo ∈ m.labels := by
  rw [← m.cover]
  simp [Inside,Mark.rect] <;> omega

theorem boxes_spec (m : Mark) (s : Parts) : m ∈ boxes s ↔ Upper.Unit.box m ∈ s := by
  induction s with
  | nil => simp [boxes]
  | cons u s ih => cases u <;> simp [boxes,ih]

theorem boxes_unique (ok : Upper.Units.Packed s) : Unique (coverList (boxes s)) := by
  induction s with
  | nil => trivial
  | cons u s ih =>
    have tail := ih ok.2
    cases u with
    | dot => exact tail
    | box m =>
      refine unique_append m.labels _ m.uniques.2 tail ?_
      intro x here next
      obtain ⟨k,hk,mem⟩ := cover_parts _ _ next
      exact ok.1 x here ⟨.box k,(boxes_spec _ _).mp hk,mem⟩

theorem cover_append (ms ts : List Mark) :
    coverList (ms++ts) = coverList ms ++ coverList ts := by
  induction ms with
  | nil => rfl
  | cons x ms ih => rw [List.cons_append,coverList,coverList,ih,List.append_assoc]

theorem collect_spec (bank : Nat → Parts) (ids : List Nat) (m : Mark) :
    m ∈ collectMarks bank ids ↔ ∃ j, j ∈ ids ∧ Upper.Unit.box m ∈ bank j := by
  induction ids with
  | nil => simp [collectMarks]
  | cons i ids ih =>
    rw [collectMarks,concat_member,boxes_spec,ih]
    constructor
    · rintro (head | ⟨j,hj,mem⟩)
      · exact ⟨i,by simp,head⟩
      exact ⟨j,by simp [hj],mem⟩
    rintro ⟨j,hj,mem⟩
    rcases List.mem_cons.mp hj with eq | tail
    · subst j
      exact .inl mem
    exact .inr ⟨j,tail,mem⟩

theorem without_spec (special : List Cell) (ms : List Mark) (m : Mark) :
    m ∈ without special ms ↔ m ∈ ms ∧ m.lo ∉ special := by
  induction ms with
  | nil => simp [without]
  | cons t ms ih =>
    rw [without]
    by_cases eq : m = t
    · subst t
      split <;> simp_all
    split <;> simp [eq,ih]

theorem head_uniqueness (uniq : Unique (coverList ms)) :
    Unique (ms.map Mark.lo) := by
  induction ms with
  | nil => trivial
  | cons m ms ih =>
    rw [coverList] at uniq
    refine ⟨?_,ih (peel _ _ uniq).2⟩
    intro same
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp same
    have mem := in_table ht (lower_left t)
    rw [eq] at mem
    exact separate uniq (lower_left m) mem

theorem without_unique (special : List Cell) (uniq : Unique (ms.map Mark.lo)) :
    Unique ((without special ms).map Mark.lo) := by
  induction ms with
  | nil => trivial
  | cons m ms ih =>
    rw [without]
    split
    · exact ih uniq.2
    refine ⟨?_,ih uniq.2⟩
    intro hit
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hit
    exact uniq.1 (List.mem_map.mpr ⟨x,((without_spec _ _ _).mp hx).1,eq⟩)

theorem cover_sublist (uniq : Unique (coverList ms)) (sub : ∀ t, t ∈ ts → t ∈ ms)
    (fresh : Unique (ts.map Mark.lo)) : Unique (coverList ts) := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    have incl : ∀ m, m ∈ ts → m ∈ ms := fun _ h => sub _ (List.mem_cons.mpr (.inr h))
    refine unique_append t.labels _ t.uniques.2 (ih incl fresh.2) ?_
    intro x hx hit
    obtain ⟨m,hm,hx'⟩ := cover_parts _ _ hit
    have first := lookup_hit uniq (sub t (by simp)) hx
    have other := lookup_hit uniq (incl _ hm) hx'
    have eq := Option.some.inj (other.symm.trans first)
    exact fresh.1 (List.mem_map.mpr ⟨m,hm,congrArg Mark.lo eq⟩)

namespace Kit.Ready

theorem printed (h : k.Ready n) (hj : j ∈ k.ids) (mem : Upper.Unit.box m ∈ k.bank j)
    (hx : x ∈ m.labels) : Printed k.drawing k.plan k.size x j := by
  obtain ⟨p,q,wire,ink,_⟩ := h.stamped _ hj _ mem _ hx
  exact ⟨p,q,wire,ink⟩

theorem inventory (h : k.Ready n) (ids : List Nat) (du : Junction.distinct ids)
    (inc : Junction.within ids k.ids) :
    Unique (coverList (collectMarks k.bank ids)) := by
  induction ids with
  | nil => trivial
  | cons i ids ih =>
    have hi := inc i (by simp)
    have sub : Junction.within ids k.ids :=
      fun _ ht => inc _ (List.mem_cons.mpr (.inr ht))
    rw [collectMarks,cover_append]
    refine unique_append _ _ (boxes_unique (h.packed i hi)) (ih du.2 sub) ?_
    intro x p q
    obtain ⟨m,hm,pm⟩ := cover_parts _ _ p
    obtain ⟨t,ht,qt⟩ := cover_parts _ _ q
    obtain ⟨j,hj,mem⟩ := (collect_spec _ _ _).mp ht
    have same := h.frame.unique (h.printed hi ((boxes_spec _ _).mp hm) pm)
      (h.printed (sub _ hj) mem qt)
    exact du.1 (same.symm ▸ hj)

theorem all_unique (h : k.Ready n) : Unique (coverList k.all) :=
  h.inventory k.ids h.frame.distinct (fun _ h => h)

theorem owner_search (h : k.Ready n) (ids : List Nat) (inc : Junction.within ids k.ids)
    (hj : j ∈ ids) (mem : Upper.Unit.box m ∈ k.bank j) :
    ownerAt k.bank m ids = j := by
  induction ids with
  | nil => contradiction
  | cons i ids ih =>
    rw [ownerAt]
    split
    · next found =>
      obtain ⟨t,ht,eq⟩ := List.mem_map.mp found
      have low := lower_left t
      rw [eq] at low
      exact h.frame.unique (h.printed (inc i (by simp)) ((boxes_spec _ _).mp ht) low)
        (h.printed (inc _ hj) mem (lower_left m))
    · next skip =>
      have old := (List.mem_cons.mp hj).resolve_left (by
        intro eq
        subst i
        exact skip (List.mem_map.mpr ⟨m,(boxes_spec _ _).mpr mem,rfl⟩))
      exact ih (fun _ ht => inc _ (List.mem_cons.mpr (.inr ht))) old

theorem owns (h : k.Ready n) (hj : j ∈ k.ids) (mem : Upper.Unit.box m ∈ k.bank j) :
    k.raw.owner m = j := h.owner_search _ (fun _ hx => hx) hj mem

#print axioms all_unique
#print axioms owns
end Kit.Ready
end Grid
