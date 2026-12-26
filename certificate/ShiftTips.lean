-- SPDX-License-Identifier: MIT
-- 以原来对齐的两条四格宽管为输入。各在切口偏移一格，得到对角桥的两种端帽。
import Twins

namespace Upper.Diagonal
open TileCharge Pipe Side Units

def seat (o : Cell) : Bool → Cell
  | false => atC o (-6) (-1)
  | true => atC o 6 (-1)

def insertAt (o : Cell) : Bool → Cell
  | false => atC o (-2) (-2)
  | true => atC o 2 0

def extension (o : Cell) (b : Bool) : Mosaic :=
  .brick (insertAt o b) (if b then .full else .thin)

def corridor (o i : Cell) := o.1-2 ≤ i.1 ∧ i.1 ≤ o.1+5 ∧ o.2-2 ≤ i.2 ∧ i.2 ≤ o.2+3

theorem align (o : Cell) (b : Bool) : Side.Fits (seat o b) (insertAt o b) (face b) := by
  cases b <;> simp [seat,insertAt,face,Side.Fits,atC] <;> omega

theorem inner (o : Cell) (b : Bool) :
    (extension o b).Free (insertAt o b) (face b).opp := by
  cases b <;> simp [Mosaic.Free,extension,face,opp,Shape.edges,macro4]

theorem outer (o : Cell) (b : Bool) :
    (extension o b).Free (capOrigin o b) (face b) := by
  cases b
  · have e : ((insertAt o false).1-2,(insertAt o false).2) = capOrigin o false := by
      simp [insertAt,capOrigin,atC]; omega
    simp [Mosaic.Free,extension,face,Shape.edges,e]
  · exact macro_walls _ _

theorem zone {o i : Cell} {b : Bool} (h : (extension o b).Occ i) :
    corridor o i ∧ (Window o i → Rim o i) ∧ (if b then o.1+2 ≤ i.1 else i.1 ≤ o.1-1) := by
  cases b <;> simp [extension,Mosaic.Occ,insertAt,Shape.occupies,Shape.h,Shape.w,
    atC,corridor,Window,Rim] at * <;> omega

structure Cut where
  o : Cell
  tube : Bool → Mosaic

namespace Cut

def Clear (a : Cut) :=
  (∀ b, (a.tube b).Legal ∧ (a.tube b).Free (seat a.o b) (face b)) ∧
  (∀ b i, (a.tube b).Occ i → ¬ corridor a.o i) ∧
  ∀ i, (a.tube false).Occ i → ¬ (a.tube true).Occ i

def halves (a : Cut) : Halves := ⟨a.o,fun b =>
  .glue (a.tube b) (extension a.o b) (seat a.o b) (insertAt a.o b) (face b)⟩

variable {a : Cut}

theorem legal (h : a.Clear) : a.halves.Legal := by
  obtain ⟨body,out,sep⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro b
    exact ⟨(body b).1,trivial,(body b).2,inner _ _,align _ _,fun i hi g => out _ i hi (zone g).1⟩
  · intro b
    rw [halves,show (Halves.mk a.o _).part b = _ from rfl]
    apply Or.inr
    exact ⟨outer _ _,.inr (by cases b <;> decide)⟩
  · intro i l r
    change (a.tube false).Occ i ∨ (extension a.o false).Occ i at l
    change (a.tube true).Occ i ∨ (extension a.o true).Occ i at r
    rcases l with u | u <;> rcases r with v | v
    · exact sep _ u v
    · exact out _ _ u (zone v).1
    · exact out _ _ v (zone u).1
    · have x := (zone u).2.2
      have y := (zone v).2.2
      simp at x y
      omega
  · intro b i hi inside
    change (a.tube b).Occ i ∨ (extension a.o b).Occ i at hi
    change Window a.o i at inside
    rcases hi with g | g
    · exact False.elim (out _ _ g (by unfold corridor; unfold Window at inside; omega))
    · exact (zone g).2.1 inside

theorem keep_other_end {p : Cell} {d : Side} {b : Bool} (free : (a.tube b).Free p d)
    (diff : p ≠ seat a.o b ∨ d ≠ face b) : (a.halves.part b).Free p d :=
  Or.inl ⟨free,diff⟩

theorem added (a : Cut) : (a.halves.part false).count = (a.tube false).count+2 ∧
    (a.halves.part true).count = (a.tube true).count+4 := ⟨rfl,rfl⟩

#print axioms legal
#print axioms keep_other_end
end Cut
end Upper.Diagonal
