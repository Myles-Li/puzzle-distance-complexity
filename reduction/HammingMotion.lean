-- SPDX-License-Identifier: MIT
import HammingBlueprint

/-! 从静态小块读出每枚方块的位移上界。镜像后的标签仍是同一套目标坐标。 -/
namespace PuzzleLogic
open SwitchCost TileCharge
open Physical (Pos Board RootPlan RootStatic Square emb)
variable {s a n : Nat} {β : Pos n} {A : Board n} {m : Mark} {r : RootPlan}

theorem turn_distance (p q : Pos n) :
    MD (emb (turn p)) (emb (turn q))=MD (emb p) (emb q) := by
  simp only [MD,emb,turn,flipFin]
  omega

theorem square_distance (h : Square A m) (p : Pos n) (v : emb p∈m.labels) :
    MD (emb (A p)) (emb p) ≤ 2 := by
  obtain ⟨ab,bd,da,gg⟩ := h
  obtain ⟨x,y,z,_⟩ := m.distances
  simp [Mark.labels] at v
  rcases v with e | e | e | e
  · rw [knownLabel da e,e,z]
    decide
  · rw [knownLabel ab e,e,x]
    decide
  · rw [knownLabel bd e,e,y]
    decide
  rw [knownLabel gg e,e]
  simp [MD]

theorem tile_distance (h : RootStatic r β A)
    (cover : ∀ c, r.tube c ≠ none → ∃ m ∈ r.marks, c ∈ m.labels) (p : Pos n) :
    MD (emb (A p)) (emb p) ≤ 2 := by
  by_cases used : r.tube (emb p)=none
  · rw [h.fixed p used]
    simp [MD]
  obtain ⟨m,mem,t⟩ := cover _ used
  exact square_distance (h.square _ mem) p t

theorem rotated_distance (h : RootStatic r β A)
    (cover : ∀ c, r.tube c ≠ none → ∃ m ∈ r.marks, c ∈ m.labels) (p : Pos n) :
    MD (emb (transform A p)) (emb p) ≤ 2 := by
  have e := turn_distance (A (turn p)) (turn p)
  rw [turn_twice] at e
  rw [transform,e]
  exact tile_distance h cover _

theorem Blueprint.displacement {f : Statement s (Fin a)} (d : Blueprint f)
    (z : Bits s) (p : Pos d.side) :
    MD (emb (transform (d.input z) p)) (emb p) ≤ 2 :=
  rotated_distance (d.fixed z) (d.cover z) p

#print axioms turn_distance
#print axioms Blueprint.displacement
end PuzzleLogic
