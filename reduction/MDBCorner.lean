-- SPDX-License-Identifier: MIT
import MDBRestore
/-!
普通调用门有一张对角线牌。它的两条最短折路，恰好各使用指定无向边中的一条。
逆向穿过两边都不可能。这些结论直接核对完整且唯一的物理步字。
-/
namespace MDVisit.Edge
def source (b : Bool) : Cell := if b then (1,1) else (0,0)
def turnEdge (b rev : Bool) : Cell × Cell :=
  if rev then ((0,1),source b) else (source b,(0,1))

theorem start (b rev : Bool) : (turnEdge b rev).1∈tap.core := by
  cases b <;> cases rev <;> decide

theorem on_word (b rev : Bool) {bit : Bool} {cs : Word} (m : cs∈tapWords bit) :
    turnEdge b rev ∈ join (emit tap cs) ↔ rev=false ∧ bit=b := by
  simp [tapWords,callsOf] at m
  rcases m with rfl|rfl|rfl <;> cases bit <;> cases b <;> cases rev <;> decide

theorem mapped (m : Mount) (p : Cell × Cell) (parts : List Word) :
    m.pair p∈join (parts.map m.map) ↔ p∈join parts := by
  rw [m.join_eq]
  exact m.mapped _ _ _
end MDVisit.Edge

namespace MDCalls.RouteBook
open MDVisit MDVisit.Edge MDJoin MDFlow MDScene
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2000
variable {T C X : Type} {w : Wire T C} {s : Split w X}
   {L : Layout s} [DecidableEq T] {guard : T} {mounts : Node T C X → Mount}
   (en : DirectedTRVB.Enum (Units T C X)) (r : Ready L) (h : Installed L guard mounts)
   [DecidableEq C] [DecidableEq X]
   {ρ : T → Bool} {xs : List (Mark T C X)}

def corner (mounts : Node T C X → Mount) (t : T) (b rev : Bool) :=
  (mounts (.inl t)).pair (turnEdge b rev)

theorem on_core (t : T) (ne : t≠guard) (b rev : Bool) :
    (corner mounts t b rev).1∈((figure en r h).part (.inl (.inl t))).core := by
  change (mounts (.inl t)).atCell (turnEdge b rev).1∈
    ((mounts (.inl t)).install (piece (C:=C) (X:=X) guard (.inl t))).core
  apply ((mounts (.inl t)).inside _ _).mpr
  simpa [piece,ne] using Edge.start b rev

theorem on_plan (installed : Installed L guard mounts) (valid : WideValid s ρ xs)
    (t : T) (ne : t≠guard) (b rev : Bool) :
    corner mounts t b rev ∈ join (plans L guard mounts (ρ guard) (series L ρ xs) (.inl (.inl t))) ↔
      rev=false ∧ ρ t=b := by
  have raw := complete valid guard (.inl t)
  rw [plans,Tape.table,series,pick_gate,installed.local_eq (build_matched ρ xs)]
  have mem : rawWord guard (.inl t) (build ρ xs)∈tapWords (ρ t) :=
    by simpa [choices,tapWords,ne] using raw
  simp only [corner,write,ne,and_false,if_false,serve,piece,Mount.reverse_word,Edge.mapped]
  exact on_word b rev mem

theorem raw_corner (en' : DirectedTRVB.Enum (Units T C X)) (draw : Ready L)
    (installed : Installed L guard mounts) (root : Root L) (v : WideValid s ρ xs)
    (t : T) (ne : t≠guard) (b rev : Bool) :
    corner mounts t b rev ∈ print L guard mounts ρ xs ↔ rev=false ∧ ρ t=b := by
  have g := series_good en' draw installed root v
  have cert := checked en' draw installed g.2
  obtain ⟨joined,localSteps⟩ := Tape.play _ g.1 (D:=figure en' draw installed)
    (fun i => (cert i).1)
  have pin := on_core en' draw installed t ne b rev
  have x0 := (figure_safe en' draw installed root _ (.inr pin) (.inr pin)).1.1
  have x1 : (corner mounts t b rev).1≠(0,1) :=
    fun eq => finish_clear en' draw installed root _ (eq ▸ pin)
  have head : corner mounts t b rev ≠ ((0,0),(1,0)) := fun eq => x0 (congrArg Prod.fst eq)
  have last : corner mounts t b rev ≠ ((0,1),(0,0)) := fun eq => x1 (congrArg Prod.fst eq)
  rw [print,word,surround,List.mem_cons,mem_cat]
  simp only [head,last,List.mem_cons,List.not_mem_nil,or_false,false_or]
  change ((corner mounts t b rev).1,(corner mounts t b rev).2) ∈ edges _ ↔ _
  rw [Tape.owned joined pin,localSteps]
  exact on_plan installed v t ne b rev

#print axioms raw_corner

end MDCalls.RouteBook

