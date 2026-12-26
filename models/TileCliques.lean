-- SPDX-License-Identifier: MIT
-- 平局盘的最短路重构图。每个非空侧恰为一个连通分量，分量内任两条路径一步相接。
import TileEqualGraph
namespace TileNet.Tie
open Physical TileCharge PuzzleLogic Separation Plateau
variable {n : Nat} {β : Pos n} {A : Board n} {w u v : List (Pos n)} {H : Prop} {i j : Bool}

theorem Primary.connected (d : Primary β A w H)
    (best : Optimal (ordinary β) A u) (alt : Optimal (ordinary β) A v)
    (l : Side β u i) (r : Side β v j) : Connected β A u v ↔ i=j := by
  constructor
  · intro trail
    have same : Side β v i := by
      apply Plateau.Reach.invariant trail (fun x => Side β x i) l
      intro x y a b e c
      obtain ⟨t,part,_⟩ := d.split _ b
      have eq := (d.edge a b c part).mp e
      exact eq.symm ▸ part
    exact d.unique alt same r
  intro eq
  exact .next (.base best) alt ((d.edge best alt l r).mpr eq)

def Other (β : Pos n) (A : Board n) (w : List (Pos n)) :=
  ∃ v, Optimal (ordinary β) A v ∧ ¬Connected β A w v

def Disconnected (β : Pos n) (A : Board n) :=
  ∃ u, Optimal (ordinary β) A u ∧ Other β A u

theorem Primary.outside (d : Primary β A w H) : Other β A w ↔ H := by
  constructor
  · rintro ⟨v,alt,no⟩
    obtain ⟨j,side,h⟩ := d.split _ alt
    apply h
    cases j
    · rfl
    exact False.elim (no ((d.connected d.best alt d.side side).mpr rfl))
  intro yes
  obtain ⟨v,alt,side⟩ := d.other yes
  exact ⟨v,alt,fun t => Bool.noConfusion ((d.connected d.best alt d.side side).mp t)⟩

theorem Primary.pieces (d : Primary β A w H) : Disconnected β A ↔ H := by
  constructor
  · rintro ⟨u,best,v,alt,no⟩
    obtain ⟨i,l,li⟩ := d.split _ best
    obtain ⟨j,r,rj⟩ := d.split _ alt
    have neq : i≠j := fun e => no ((d.connected best alt l r).mpr e)
    cases i with
    | false => exact li rfl
    | true =>
      cases j with
      | false => exact rj rfl
      | true => contradiction
  intro yes
  exact ⟨w,d.best,d.outside.mpr yes⟩

structure Cliques (β : Pos n) (A : Board n) (w : List (Pos n)) (H : Prop) : Prop where
  spec : Primary β A w H
  unique : ∀ u, Optimal (ordinary β) A u → ∀ i j, Side β u i → Side β u j → i=j
  complete : ∀ u v, Optimal (ordinary β) A u → Optimal (ordinary β) A v →
    ∀ i j, Side β u i → Side β v j →
      (Edge β u v ↔ i=j) ∧ (Connected β A u v ↔ i=j)
  second : Other β A w ↔ H
  disconnected : Disconnected β A ↔ H

theorem Primary.cliques (d : Primary β A w H) : Cliques β A w H :=
  ⟨d,fun _ u _ _ => d.unique u,
    fun _ _ p q _ _ l r => ⟨d.edge p q l r,d.connected p q l r⟩,
    d.outside,d.pieces⟩

#print axioms Primary.cliques
end TileNet.Tie

namespace TileNet.Formula
open Physical PuzzleLogic Tie
variable {I : Type} [DecidableEq I] (q : Form I)

theorem reconfiguration :
    let r := (equalPuzzle q).restore
    Cliques r.blank r.board r.path (∃ x, sat q x) :=
  (equal_correct q).cliques

theorem equal_result :
    let r := (equalPuzzle q).restore
    Optimal (ordinary r.blank) r.board r.path ∧
    (Other r.blank r.board r.path ↔ ∃ x, sat q x) ∧
    (Disconnected r.blank r.board ↔ ∃ x, sat q x) :=
  ⟨(equal_correct q).best,(reconfiguration q).second,(reconfiguration q).disconnected⟩

#print axioms reconfiguration
#print axioms equal_result
end TileNet.Formula

