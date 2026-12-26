-- SPDX-License-Identifier: MIT
-- 根口两张牌加入后，稀疏牌表满足真实有限盘所需的全部覆盖、唯一性和界内条件。
import MDExposure
import MDRoot
import MDReal
namespace MDCalls
open MDFlow MDScene MDVisit MDJoin
variable {T C X : Type} {w : Wire T C} {s : Split w X}
  {L : Layout s} {x : Cell}

theorem floorplan.safe (m : floorplan L x) (r : Ready L) (z : Root L) :
    x≠(0,0) ∧ x≠(1,1) := by
  have off := m.clear r
  simpa [z.core] using off

theorem Root.first (z : Root L) : floorplan L (1,0) := by
  rw [← z.output]
  exact .inl ⟨none,track_early L none⟩

theorem Root.last (z : Root L) : floorplan L (0,1) := by
  rw [← z.input]
  exact .inl (tip_track L false none)

theorem Root.barrier (z : Root L) (r : Ready L) : inside L.n (1,1) :=
  r.localFit none _ (by simp [z.core])

variable [DecidableEq T] {guard : T} {mounts : Node T C X → Mount}
  (e : DirectedTRVB.Enum (Units T C X)) (r : Ready L) (h : Installed L guard mounts)

theorem figure_shield (z : Root L) : Shield (figure e r h).base := by
  intro x a m y mid
  exact (segment_used e r h m mid).safe r z

theorem figure_first (z : Root L) : (1,0)∉(figure e r h).base.map Prod.fst :=
  fun m => ((figure_start e r h _).mp m).2 z.output.symm

theorem figure_last (z : Root L) : (0,1)∉(figure e r h).base.map Prod.snd :=
  fun m => ((figure_end e r h _).mp m).2 z.input.symm

theorem figure_short (x a : Cell) (m : (x,a)∈shell (figure e r h).base) : md x a≤2 := by
  rcases List.mem_cons.mp m with e|m
  · cases e; decide
  rcases List.mem_cons.mp m with e|m
  · cases e; decide
  exact base_short _ _ _ _ _ m

theorem add_root {a : Cell} (tip_in : floorplan L a) (x : Cell) :
    (x=a ∨ x=(1,1) ∨ floorplan L x ∧ x≠a) ↔ floorplan L x ∨ x=(1,1) := by
  constructor
  · rintro (rfl|eq|⟨m,_⟩)
    · exact .inl tip_in
    · exact .inr eq
    exact .inl m
  rintro (m|eq)
  · by_cases same : x=a
    · exact .inl same
    exact .inr (.inr ⟨m,same⟩)
  exact .inr (.inl eq)

theorem shell_source (z : Root L) (x : Cell) :
    x∈(shell (figure e r h).base).map Prod.fst ↔ floorplan L x ∨ x=(1,1) := by
  simp only [shell,List.map_cons,List.mem_cons,figure_start,z.output]
  exact add_root z.first x

theorem shell_target (z : Root L) (x : Cell) :
    x∈(shell (figure e r h).base).map Prod.snd ↔ floorplan L x ∨ x=(1,1) := by
  simp only [shell,List.map_cons,List.mem_cons,figure_end,z.input]
  exact add_root z.last x

theorem figure_board (z : Root L) : BoardOK L.n (shell (figure e r h).base) := by
  refine ⟨?_,?_,?_,fun x => (shell_source e r h z x).trans (shell_target e r h z x).symm,?_,?_⟩
  · have f := z.barrier r
    unfold inside at f
    omega
  · simp only [shell,List.map_cons,Fresh,List.mem_cons]
    refine ⟨fun hit => hit.elim (by decide) (figure_first e r h z),?_,(figure e r h).start⟩
    exact fun hit => (((figure_start e r h _).mp hit).1.safe r z).2 rfl
  · simp only [shell,List.map_cons,Fresh,List.mem_cons]
    refine ⟨fun hit => hit.elim (by decide) (figure_last e r h z),?_,(figure e r h).endOK⟩
    exact fun hit => (((figure_end e r h _).mp hit).1.safe r z).2 rfl
  · intro x hit
    rcases (shell_source e r h z _).mp hit with m|rfl
    · exact m.fit r
    exact z.barrier r
  intro hit
  rcases (shell_source e r h z _).mp hit with m|eq
  · exact (m.safe r z).1 rfl
  contradiction

theorem figure_safe (z : Root L) (u : Units T C X) {x y : Cell}
    (a : x∈((figure e r h).part u).ins ∨ x∈((figure e r h).part u).core)
    (b : y∈((figure e r h).part u).outs ∨ y∈((figure e r h).part u).core) :
    (x≠(0,0) ∧ x≠(1,1)) ∧ (y≠(0,0) ∧ y≠(1,1)) :=
  ⟨((depot_dst h _ _).mp (mem_cat.mpr a.symm)).used.safe r z,
    ((depot_src h _ _).mp (mem_cat.mpr b.symm)).used.safe r z⟩

#print axioms figure_shield
#print axioms figure_first
#print axioms figure_last
#print axioms figure_short
#print axioms shell_source
#print axioms shell_target
#print axioms figure_board
#print axioms figure_safe

-- MARKER
end MDCalls
