-- SPDX-License-Identifier: MIT
-- 整条管沿主对角线翻转，门次序、前驱共边与方块贴合保持。供纵向端头和开关共用。
import Corner
import Twins

namespace Upper.Corner
open TileCharge Physical Units

def flip (i : Bool) (p : Cell) := coord i p.1 p.2
def flipUnit (i : Bool) : Unit → Unit
  | .box m => .box (flipMark i m)
  | .dot p => .dot (flip i p)

def mirror (i : Bool) (s : Net) := s.map (flipUnit i)
def rebase (i : Bool) (P : Cell → Prop) := fun p => P (flip i p)

@[simp] theorem flip_flip (i : Bool) (p : Cell) : flip i (flip i p) = p := by
  cases i <;> rfl

theorem reverse_eq {i : Bool} {p q : Cell} (h : flip i p = flip i q) : p = q := by
  simpa using congrArg (flip i) h

theorem same_adj (i : Bool) {p q : Cell} : Adj (flip i p) (flip i q) ↔ Adj p q := by
  cases i <;> simp [flip,coord,Adj,or_comm]

theorem flip_gate (i : Bool) (m : Mark) : (flipMark i m).g = flip i m.g := by
  cases i <;> rfl

theorem flip_labels (i : Bool) (u : Unit) (p : Cell) :
    (flipUnit i u).Has (flip i p) ↔ u.Has p := by
  cases u with
  | dot q => exact ⟨reverse_eq,fun h => congrArg (flip i) h⟩
  | box m =>
    rw [flipUnit,box_pad,box_pad]
    cases i <;> simp [Pipe.Pad,flip,flipMark,coord] <;> omega

theorem flip_gate_unit (i : Bool) (u : Unit) : (flipUnit i u).gate = flip i u.gate := by
  cases u with
  | dot => rfl
  | box m => exact flip_gate _ _

theorem flip_in (i : Bool) (s : Net) (p : Cell) : Has (mirror i s) (flip i p) ↔ Has s p := by
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact ⟨v,hv,(flip_labels i v p).mp h⟩
  · rintro ⟨u,hu,h⟩
    exact ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,(flip_labels _ _ _).mpr h⟩

theorem flip_packed (i : Bool) {s : Net} (h : Packed s) : Packed (mirror i s) := by
  induction s with
  | nil => trivial
  | cons u s ih =>
    obtain ⟨no,p⟩ := h
    refine ⟨?_,ih p⟩
    intro x ux sx
    apply no (flip i x)
    · apply (flip_labels i u _).mp
      rwa [flip_flip]
    · apply (flip_in i s _).mp
      rwa [flip_flip]

theorem flip_counts (i : Bool) (s : Net) :
    total Unit.boxes (mirror i s) = total Unit.boxes s ∧
    total Unit.dots (mirror i s) = total Unit.dots s := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons u s ih =>
    change Unit.boxes (flipUnit i u) + total Unit.boxes (mirror i s) =
        Unit.boxes u + total Unit.boxes s ∧
      Unit.dots (flipUnit i u) + total Unit.dots (mirror i s) = Unit.dots u + total Unit.dots s
    rw [ih.1,ih.2]
    cases u <;> exact ⟨rfl,rfl⟩

theorem flip_open (i : Bool) {x : Cell} {P : Cell → Prop} :
    Open P (flip i x) ↔ Open (rebase i P) x := by
  constructor
  · rintro (h | ⟨p,h,adj⟩)
    · exact .inl h
    · exact .inr ⟨flip i p,by rwa [rebase,flip_flip],
        (same_adj i).mp (by rwa [flip_flip])⟩
  · rintro (h | ⟨p,h,adj⟩)
    · exact .inl h
    · exact .inr ⟨flip i p,h,(same_adj i).mpr adj⟩

theorem flip_closed {i : Bool} {s : Net} {P : Cell → Prop}
    (h : Closed (mirror i s) P) : Closed s (rebase i P) := by
  intro u hu ready p hp
  have mem : flipUnit i u ∈ mirror i s := List.mem_map.mpr ⟨u,hu,rfl⟩
  exact h _ mem (by rw [flip_gate_unit]; exact (flip_open _).mpr ready) _ ((flip_labels _ _ _).mpr hp)

theorem flip_all {i : Bool} {s : Net} {P : Cell → Prop}
    (h : All (rebase i P) s) : All P (mirror i s) := by
  intro p hp
  have e := h (flip i p) ((flip_in i s _).mp (by rwa [flip_flip]))
  rwa [rebase,flip_flip] at e

theorem mirrored_entry {i : Bool} {a : Pipe.Mosaic} {s : List Pipe.Hop}
    (w : a.Wound s) {p : Cell} {d : Pipe.Side} (free : a.Free p d)
    {P : Cell → Prop} (cl : Closed (mirror i (Pipe.net s)) P)
    (entry : Open P (flip i (Pipe.Side.cap p d))) : All P (mirror i (Pipe.net s)) :=
  flip_all (w.enter free (flip_closed cl) ((flip_open i).mp entry))

#print axioms mirrored_entry
#print axioms flip_packed
end Upper.Corner
