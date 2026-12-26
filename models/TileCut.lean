-- SPDX-License-Identifier: MIT
-- 等长平台几何性质适用于真实交付的全部低费走法。后续无需再访问原料、图和绘图的内部结构。
import TileLeaf
namespace TileNet.Plateau
open Physical TileCharge PuzzleLogic Separation
variable {n : Nat} {β : Pos n} {A : Board n} {w u : List (Pos n)} {H : Prop}

def Band (β : Pos n) (A : Board n) (L : Nat) (u : List (Pos n)) :=
  (ordinary β).valid A u ∧ u.length≤L

structure Cut (β : Pos n) (A : Board n) (w : List (Pos n)) (H : Prop) : Prop where
  spec : Frame.Witness β A w H
  thin : ∀ u, Band β A w.length u → Thin β u

theorem from_board {d : RootPlan}
    (st : RootStatic d β A) (bias : d.bias=1) (len : w.length=d.reference)
    (ok : Frame.Witness (turn β) (transform A) (w.map turn) H) :
    Cut (turn β) (transform A) (w.map turn) H := by
  refine ⟨ok,?_⟩
  intro u band
  have h : Walk β A β (u.map turn) id β :=
    turn_restore ((move_iff ok.blank _).mp band.1)
  have l := band.2
  rw [List.length_map,len] at l
  have no := not_wide h st bias (by simpa)
  unfold Thin trace
  rw [turn_twice]
  exact no

theorem Cut.reference (h : Cut β A w H) : Upper β w := no_visit h.spec.avoids

theorem Cut.avoid (h : Cut β A w H) (good : (ordinary β).valid A u)
    (short : u.length<w.length) : avoids β u true :=
  no_visit (h.spec.gap u good short).2.2.2

theorem Cut.cheaper (h : Cut β A w H) (good : (ordinary β).valid A u)
    (short : u.length<w.length) : ¬ Upper β u := by
  intro upper
  obtain ⟨p,_,_,atp,eq,_⟩ := (h.spec.gap u good short).2.2.1
  have p0 : sideStep false∈trace β u := by
    unfold trace
    rw [eq]
    simp [atp]
  obtain ⟨x,hx,loc⟩ := List.mem_map.mp p0
  change x∈(β::u).map turn at hx
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hx
  exact upper r mem loc

theorem Cut.expensive (h : Cut β A w H) (good : Band β A w.length u)
    (upper : Upper β u) : u.length=w.length := by
  exact Nat.le_antisymm good.2 (Nat.le_of_not_lt (fun lt => h.cheaper good.1 lt upper))

#print axioms from_board
#print axioms Cut.expensive
end TileNet.Plateau

namespace TileNet.Frame.Site
open Physical PuzzleLogic AIG DirectedTRVB Plateau
variable {I G : Type} [DecidableEq I] [DecidableEq G] {d : Circuit I G}
    {ii : Enum (Option I)} {gg : Enum (Option G)}
    (g : AIG.Frame.Blueprint (Guard.circuit d) ii gg none) (l : Layers d)

theorem cut :
    let r := (deliver g l).restore
    Cut r.blank r.board r.path (∃ x, eval l x=true) := by
  letI := g.q.eq
  let pick : Fin 0 → I := Fin.elim0
  have one : Marked.Injective pick := fun {i} => Fin.elim0 i
  let h := paper g pick one Fin.elim0
  have st := h.placed.static (at_corner g 0)
  have exactFee := (trace_ok g pick one Fin.elim0 l).2.1
  unfold deliver
  rw [Instance.reload]
  have st' : RootStatic h.kit.plan (home g 0) (beginBoard g pick one Fin.elim0) := st
  change (trace g pick one Fin.elim0 l).length=h.kit.plan.reference at exactFee
  have correct := (decision_ok g l).1
  dsimp only [decision,output] at correct ⊢
  exact from_board st' (by rfl) exactFee correct

end TileNet.Frame.Site

namespace TileNet.Formula
open Physical PuzzleLogic Plateau TileNet.Frame
variable {I : Type} [DecidableEq I] (q : Form I)

theorem band_cut :
    let r := (puzzle q).restore
    Cut r.blank r.board r.path (∃ x, sat q x) := by
  have h := Site.cut (draw q) (chip q).schedule
  rw [propext (accepts q)] at h
  exact h

#print axioms band_cut
end TileNet.Formula



