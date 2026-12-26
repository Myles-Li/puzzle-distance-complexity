-- SPDX-License-Identifier: MIT
-- 牌的源格与目标格覆盖同一片区域，仅各缺根口的一格。两张根牌另由 shell 加入。
import MDFigure
namespace MDCalls
open MDFlow MDScene MDVisit MDJoin
variable {T C X : Type} {w : Wire T C} {s : Split w X}
  {L : Layout s} {p i : Wide T C X} {x : Cell} {b : Bool}
  {g : Node T C X} {u : Units T C X}

def floorplan (L : Layout s) (x : Cell) :=
  (∃ i,x∈L.track i) ∨ (∃ g,x∈L.core (some g))

theorem floorplan.fit (m : floorplan L x) (r : Ready L) : inside L.n x := by
  rcases m with ⟨i,t⟩|⟨g,t⟩
  · exact r.fit _ _ t
  exact r.localFit _ _ t

theorem floorplan.clear (m : floorplan L x) (r : Ready L) : x∉L.core none := by
  intro a
  rcases m with ⟨i,t⟩|⟨g,t⟩
  · exact r.clear _ _ _ t a
  have eq := r.separate _ _ _ t a
  contradiction

theorem place.used (m : place L b u x) : floorplan L x := by
  cases u with
  | inl g =>
    rcases m with c|⟨i,_,rfl⟩
    · exact .inr ⟨g,c⟩
    exact .inl (tip_track L _ _)
  | inr i => exact .inl ⟨i,wireAt.track m⟩

theorem place.missing (m : place L b u x) (r : Ready L) : x≠tip L b none := by
  rintro rfl
  cases u with
  | inl g =>
    rcases m with c|⟨i,_,e⟩
    · exact clear_tip r _ _ _ c
    have eq := tip_inj r _ e
    contradiction
  | inr i =>
    exact Or.elim m (tip_off r _ _ _) (tip_cross r _ _ _)

theorem used_tip (L : Layout s) (b : Bool) (p : Wide T C X)
    (not_root : tip L b p≠tip L b none) : ∃ u,place L b u (tip L b p) := by
  cases p with
  | none => exact False.elim (not_root rfl)
  | some i => exact ⟨.inl (node i),Or.inr ⟨i,rfl,rfl⟩⟩

theorem used_back (L : Layout s) (b : Bool) (p : Wide T C X) :
    ∃ u,place L b u (tip L (!b) p) := by
  obtain ⟨i,rfl⟩ := leg_onto s b p
  exact ⟨.inr i,Or.inr rfl⟩

theorem used_iff (r : Ready L) (b : Bool) (x : Cell) :
    (∃ u,place L b u x) ↔ floorplan L x ∧ x≠tip L b none := by
  constructor
  · rintro ⟨u,m⟩
    exact ⟨m.used,m.missing r⟩
  rintro ⟨⟨i,m⟩|⟨g,m⟩,off⟩
  · rcases (track_mem L i x).mp m with rfl|t|rfl
    · cases b
      · exact used_back L false i
      exact used_tip L true i off
    · exact ⟨.inr i,Or.inl t⟩
    cases b
    · exact used_tip L false (s.next i) off
    exact used_back L true (s.next i)
  exact ⟨.inl g,Or.inl m⟩

variable [DecidableEq T] {guard : T} {mounts : Node T C X → Mount}
  (e : DirectedTRVB.Enum (Units T C X)) (r : Ready L) (h : Installed L guard mounts)

theorem figure_start (x : Cell) : x∈(figure e r h).base.map Prod.fst ↔
    floorplan L x ∧ x≠L.outp none :=
  (figure_src e r h x).trans (used_iff r true x)

theorem figure_end (x : Cell) : x∈(figure e r h).base.map Prod.snd ↔
    floorplan L x ∧ x≠L.inp none :=
  (figure_dst e r h x).trans (used_iff r false x)

theorem core_used (u : Units T C X) (m : x∈((figure e r h).part u).core) :
    floorplan L x :=
  place.used ((depot_src h _ _).mp (mem_cat.mpr (Or.inl m)))

theorem segment_used {x z y : Cell} (m : (x,z)∈(figure e r h).base)
    (mid : md x y+md y z=md x z) : floorplan L y := by
  by_cases ex : y=x
  · subst y
    exact ((figure_start e r h x).mp (List.mem_map.mpr ⟨_,m,rfl⟩)).1
  by_cases ez : y=z
  · subst y
    exact ((figure_end e r h z).mp (List.mem_map.mpr ⟨_,m,rfl⟩)).1
  obtain ⟨u,t⟩ := (figure e r h).mem.mp m
  exact core_used e r h u (((figure e r h).well u).middle x z t y mid ex ez)

theorem base_short (x z : Cell) (m : (x,z)∈(figure e r h).base) : md x z≤2 := by
  obtain ⟨u,t⟩ := (figure e r h).mem.mp m
  exact ((figure e r h).well u).short x z t

#print axioms floorplan.fit
#print axioms floorplan.clear
#print axioms used_iff
#print axioms figure_start
#print axioms figure_end
#print axioms segment_used
#print axioms base_short

-- MARKER
end MDCalls
