-- SPDX-License-Identifier: MIT
-- 实际总牌表包含每道非根门及每个有向直达段各一次。
import MDLocation
import MDRoadProof
namespace MDCalls
open MDFlow MDScene MDVisit MDJoin
variable {T C X : Type} {w : Wire T C} {s : Split w X}
  {L : Layout s} [DecidableEq T] {guard : T} {mounts : Node T C X → Mount}

def depot (L : Layout s) (guard : T) (mounts : Node T C X → Mount) :
    Units T C X → Piece
  | .inl g => mounted guard mounts g
  | .inr i => road (L.outp i) (L.mid i) (L.inp (s.next i))

theorem depot_well (r : Ready L) (guard : T) (mounts : Node T C X → Mount)
    (u : Units T C X) : Well (depot L guard mounts u) := by
  rcases u with g|i
  · exact well _ _ _
  exact road_well (r.link i) (r.single i)

theorem depot_src (h : Installed L guard mounts) (u : Units T C X) (x : Cell) :
    x∈(depot L guard mounts u).core++(depot L guard mounts u).outs ↔ place L true u x := by
  rw [mem_cat]
  rcases u with g|i
  · simp only [depot,h.outs,place,gateAt,h.core,tip,ite_true]
  exact or_congr Iff.rfl (by simp [depot,road,tip,leg])

theorem depot_dst (h : Installed L guard mounts) (u : Units T C X) (x : Cell) :
    x∈(depot L guard mounts u).core++(depot L guard mounts u).ins ↔ place L false u x := by
  rw [mem_cat]
  rcases u with g|i
  · simp only [depot,h.ins,place,gateAt,h.core,tip,Bool.false_eq_true,if_false]
  exact or_congr Iff.rfl (by simp [depot,road,tip,leg])

theorem enum_clean {A : Type} {xs : List A} (h : DirectedTRVB.Apart xs) : Fresh xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ⟨h.1,ih h.2⟩

def figure (e : DirectedTRVB.Enum (Units T C X)) (r : Ready L)
    (h : Installed L guard mounts) : Dock (Units T C X) where
  ids := e.seq
  all := e.every
  clean := enum_clean e.clean
  part := depot L guard mounts
  well := depot_well r guard mounts
  src := fun i j x a b => place_unique r true i j x
    ((depot_src h _ _).mp a) ((depot_src h _ _).mp b)
  dst := fun i j x a b => place_unique r false i j x
    ((depot_dst h _ _).mp a) ((depot_dst h _ _).mp b)

variable (e : DirectedTRVB.Enum (Units T C X)) (r : Ready L) (h : Installed L guard mounts)

theorem figure_gate (g : Node T C X) :
    (figure e r h).part (.inl g)=mounted guard mounts g := rfl

theorem figure_wire (i : Wide T C X) :
    (figure e r h).part (.inr i)=road (L.outp i) (L.mid i) (L.inp (s.next i)) := rfl

theorem figure_src (x : Cell) : x∈(figure e r h).base.map Prod.fst ↔
    ∃ u,place L true u x := by
  rw [Dock.base,Dock.mapped]
  exact exists_congr (fun i => ((figure e r h).well i).source x |>.trans (depot_src h i x))

theorem figure_dst (x : Cell) : x∈(figure e r h).base.map Prod.snd ↔
    ∃ u,place L false u x := by
  rw [Dock.base,Dock.mapped]
  exact exists_congr (fun i => ((figure e r h).well i).target x |>.trans (depot_dst h i x))

#print axioms depot_well
#print axioms depot_src
#print axioms depot_dst
#print axioms figure
#print axioms figure_src
#print axioms figure_dst

-- MARKER
end MDCalls
