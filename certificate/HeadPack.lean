-- SPDX-License-Identifier: MIT
-- 端头预留区域，排除星格、叶块与远处管身重合。
import HeadUpper

namespace Upper.Corner
open TileCharge Physical Units

def reserved (e : Int) (i : Bool) (p : Cell) :=
  e-2 ≤ along i p ∧ along i p ≤ e+3 ∧ 0 ≤ across i p ∧ across i p ≤ 5 ∧
    (along i p < e+2 ∨ 4 ≤ across i p)

theorem base_packed (e : Int) (b : Bool) : Units.Packed (surround e false b) := by
  cases b <;>
    simp [surround,shell,capMarks,leaves,extras,stars,Units.Packed,Has,Unit.Has,
      Unit.tree,Tree.Has,Pipe.labels,Pipe.Pad,U,H,G,F,B,stamp,flipMark,tile,loc,coord]
  all_goals repeat first | constructor | (rintro ⟨x,y⟩; simp; omega)

theorem flipped (e : Int) (i b : Bool) :
    mirror i (surround e false b) = surround e i b := by
  cases i <;> cases b <;> rfl

theorem surround_packed (e : Int) (i b : Bool) : Units.Packed (surround e i b) := by
  rw [← flipped]
  exact flip_packed _ (base_packed _ _)

theorem base_reserved {e : Int} {b : Bool} {p : Cell} (h : Has (surround e false b) p) :
    reserved e false p := by
  rcases p with ⟨x,y⟩
  cases b <;>
    simp [surround,shell,capMarks,leaves,extras,stars,Has,Unit.Has,Unit.tree,Tree.Has,
      Pipe.labels,Pipe.Pad,U,H,G,F,B,stamp,flipMark,tile,loc,coord,reserved,along,across] at h ⊢ <;>
    omega

theorem surround_reserved {e : Int} {i b : Bool} {p : Cell} (h : Has (surround e i b) p) :
    reserved e i p := by
  have mem : Has (surround e false b) (flip i p) := by
    rw [← flip_in i,flipped,flip_flip]
    exact h
  have loc := base_reserved mem
  cases i <;> exact loc

theorem branch_packed {e : Int} {a : Pipe.Mosaic} {s : List Pipe.Hop} (w : a.Wound s)
    (legal : a.Legal) (space : ∀ p, a.Occ p → ¬ reserved e false p) (i b : Bool) :
    Units.Packed (branch e i b s) := by
  rw [branch,pack_cat]
  refine ⟨flip_packed i (w.packed legal),surround_packed _ _ _,?_⟩
  intro p hp hz
  apply space (flip i p)
  · rw [← w.cover,← flip_in i,flip_flip]
    exact hp
  · have h := surround_reserved hz
    cases i <;> exact h

theorem branch_board (e : Int) (i b c : Bool) (s : List Pipe.Hop) (m : Mark) :
    Unit.box m ∈ branch e i b s ↔ Unit.box m ∈ branch e i c s := by
  cases b <;> cases c <;> simp [branch,surround,extras,stars,mem_cat]

#print axioms branch_packed
#print axioms branch_board
end Upper.Corner
