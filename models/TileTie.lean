-- SPDX-License-Identifier: MIT
-- 平局版。给出一条保证最短的路径，所有最短路径各自只使用角格的一侧。
import TilePlateau
namespace TileNet.Tie
open TileCharge Physical PuzzleLogic Separation
variable {n : Nat} {β : Pos n} {A : Board n} {w u : List (Pos n)} {H : Prop}

def Side (β : Pos n) (u : List (Pos n)) (i : Bool) := avoids β u (!i)

structure Primary (β : Pos n) (A : Board n) (w : List (Pos n)) (H : Prop) : Prop where
  corner : Corner β
  perm : Perm A
  blank : A β=β
  best : Optimal (ordinary β) A w
  length : 2≤w.length ∧ w.length≤2*(n*n)
  motion : ∀ x, MD (emb (A x)) (emb x)≤2
  side : Side β w true
  split : ∀ u, Optimal (ordinary β) A u → ∃ i, Side β u i ∧ (i=false → H)
  other : H → ∃ u, Optimal (ordinary β) A u ∧ Side β u false

structure Raw (β : Pos n) (A : Board n) (w : List (Pos n)) (H : Prop) : Prop where
  corner : emb β=corner0
  best : ShortestClosed β A w
  length : 2≤w.length ∧ w.length≤2*(n*n)
  motion : ∀ x, MD (emb (transform A x)) (emb x)≤2
  side : sideStep false∉(β::w).map emb
  split : ∀ u, ShortestClosed β A u → ∃ i, sideStep (!i)∉(β::u).map emb ∧ (i=false → H)
  other : H → ∃ u, ShortestClosed β A u ∧ sideStep true∉(β::u).map emb

theorem rotate_best (h : ShortestClosed β A u) :
    Optimal (ordinary (turn β)) (transform A) (u.map turn) := by
  have path := turn_solve h.1
  have init := closedHole (β:=turn β) (A:=transform A) ⟨_,path⟩
  have ok := (move_iff init _).mpr path
  refine ⟨ok,⟨_,ok,Nat.le_refl _⟩,?_⟩
  intro v good
  have l := h.2 _ (turn_restore ((move_iff init _).mp good))
  simpa only [ordinary,List.length_map] using l

theorem rotate_side {i : Bool} (h : sideStep (!i)∉(β::u).map emb) :
    Side (turn β) (u.map turn) i := by
  apply no_visit
  rw [turn_twice,Frame.turn_list]
  exact h

theorem Raw.flip (r : Raw β A w H) :
    Primary (turn β) (transform A) (w.map turn) H := by
  have reach : PuzzleLogic.Reach (physical (turn β)) (transform A) := ⟨_,turn_solve r.best.1⟩
  have init := closedHole reach
  refine ⟨turn_corner _ r.corner,closedPerm reach,init,rotate_best r.best,
    by rw [List.length_map]; exact r.length,r.motion,rotate_side r.side,?_,?_⟩
  · intro v best
    have low : ShortestClosed β A (v.map turn) := by
      refine ⟨turn_restore ((move_iff init _).mp best.1),?_⟩
      intro s legal
      have le := best.2.2 _ ((move_iff init _).mpr (turn_solve (A:=A) (β:=β) legal))
      simpa only [ordinary,List.length_map] using le
    obtain ⟨i,side,flag⟩ := r.split _ low
    exact ⟨i,no_visit (by rw [turn_twice]; exact side),flag⟩
  intro yes
  obtain ⟨s,ok,side⟩ := r.other yes
  exact ⟨_,rotate_best ok,rotate_side side⟩

#print axioms Raw.flip
end TileNet.Tie

