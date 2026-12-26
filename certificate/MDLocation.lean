-- SPDX-License-Identifier: MIT
-- 每个端口是一路直达段的端点。两类归属分别使用数字牌源格、数字牌目标格。
import MDCallResult
import MDDock
import MDRoad
namespace MDCalls
open MDFlow MDScene MDVisit MDJoin
abbrev Units (T C X : Type) := Sum (Node T C X) (Wide T C X)

variable {T C X : Type} {w : Wire T C} {s : Split w X}
  {L : Layout s} {p q i : Wide T C X} {x : Cell}

structure Root (L : Layout s) : Prop where
  output : L.outp none=(1,0)
  input : L.inp none=(0,1)
  core : L.core none=[(0,0),(1,1)]

-- true 对应源格，false 对应目标格。单元的输出端上放置本单元的牌。
def tip (L : Layout s) (b : Bool) (p : Wide T C X) :=
  if b then L.outp p else L.inp p
def leg (s : Split w X) (b : Bool) (i : Wide T C X) := if b then s.next i else i

theorem track_mem (L : Layout s) (i : Wide T C X) (x : Cell) :
    x∈L.track i ↔ x=L.outp i ∨ x∈L.mid i ∨ x=L.inp (s.next i) := by
  simp [Layout.track,mem_cat]

theorem track_early (L : Layout s) (i : Wide T C X) : L.outp i∈L.track i :=
  (track_mem _ _ _).mpr (.inl rfl)

theorem track_inner (L : Layout s) (hit : x∈L.mid i) : x∈L.track i :=
  (track_mem _ _ _).mpr (.inr (.inl hit))

theorem track_late (L : Layout s) (i : Wide T C X) : L.inp (s.next i)∈L.track i :=
  (track_mem _ _ _).mpr (.inr (.inr rfl))

theorem separate_ends (r : Ready L) (i : Wide T C X) :
    L.outp i ≠ L.inp (s.next i) ∧ L.outp i∉L.mid i ∧ L.inp (s.next i)∉L.mid i := by
  have f := r.single i
  rw [Layout.track,Fresh,clean_cat] at f
  exact ⟨fun eq => f.1 (mem_cat.mpr (.inr (by simp [eq]))),
    fun m => f.1 (mem_cat.mpr (.inl m)),
    fun m => f.2.2.2 _ m (by simp)⟩

theorem tip_track (L : Layout s) (b : Bool) (p : Wide T C X) :
    ∃ i,tip L b p∈L.track i := by
  cases b
  · obtain ⟨i,rfl⟩ := s.bij.2 p
    exact ⟨i,track_late L i⟩
  exact ⟨p,track_early L p⟩

theorem tip_inj (r : Ready L) (b : Bool) (eq : tip L b p=tip L b q) : p=q := by
  cases b
  · obtain ⟨i,rfl⟩ := s.bij.2 p
    obtain ⟨j,rfl⟩ := s.bij.2 q
    exact congrArg s.next (r.only i j _ (track_late L i)
      (show tip L false (s.next i)∈L.track j from eq.symm ▸ track_late L j))
  exact r.only p q _ (track_early L p)
    (show tip L true p∈L.track q from eq.symm ▸ track_early L q)

theorem tip_off (r : Ready L) (b : Bool) (p i : Wide T C X) : tip L b p∉L.mid i := by
  intro m
  cases b
  · obtain ⟨j,rfl⟩ := s.bij.2 p
    have e := r.only _ _ _ (track_late L j) (track_inner L m)
    subst i
    exact (separate_ends r _).2.2 m
  have e := r.only _ _ _ (track_early L p) (track_inner L m)
  subst i
  exact (separate_ends r _).2.1 m

theorem cross_ends (r : Ready L) (p q : Wide T C X) : L.outp p≠L.inp q := by
  obtain ⟨j,rfl⟩ := s.bij.2 q
  intro e
  have same := r.only p j _ (track_early L p) (e.symm ▸ track_late L j)
  subst j
  exact (separate_ends r p).1 e

theorem tip_cross (r : Ready L) (b : Bool) (p q : Wide T C X) :
    tip L b p≠tip L (!b) q := by
  cases b
  · exact Ne.symm (cross_ends r q p)
  exact cross_ends r p q

theorem leg_on (L : Layout s) (b : Bool) (i : Wide T C X) :
    tip L (!b) (leg s b i)∈L.track i := by
  cases b
  · exact track_early L i
  exact track_late L i

theorem leg_onto (s : Split w X) (b : Bool) (p : Wide T C X) :
    ∃ i,leg s b i=p := by
  cases b
  · exact ⟨p,rfl⟩
  exact s.bij.2 p

def gateAt (L : Layout s) (b : Bool) (g : Node T C X) (x : Cell) :=
  x∈L.core (some g) ∨ ∃ i,node i=g ∧ x=tip L b (some i)
def wireAt (L : Layout s) (b : Bool) (i : Wide T C X) (x : Cell) :=
  x∈L.mid i ∨ x=tip L (!b) (leg s b i)
def place (L : Layout s) (b : Bool) (u : Units T C X) (x : Cell) :=
  match u with
  | .inl g => gateAt L b g x
  | .inr i => wireAt L b i x

variable {b : Bool} {g k : Node T C X} {j : Wide T C X}

theorem wireAt.track (m : wireAt L b i x) : x∈L.track i := by
  rcases m with mid|rfl
  · exact track_inner L mid
  exact leg_on _ _ _

theorem clear_tip (r : Ready L) (b : Bool) (p : Wide T C X)
    (g : UnitId T C X) : tip L b p∉L.core g := by
  obtain ⟨i,m⟩ := tip_track L b p
  exact r.clear i g _ m

theorem gate_unique (r : Ready L) (left : gateAt L b g x) (right : gateAt L b k x) : g=k := by
  rcases left with a|⟨i,rfl,rfl⟩
  · rcases right with c|⟨j,rfl,rfl⟩
    · exact Option.some.inj (r.separate _ _ _ a c)
    exact False.elim (clear_tip r _ _ _ a)
  rcases right with c|⟨j,rfl,eq⟩
  · exact False.elim (clear_tip r _ _ _ c)
  exact congrArg node (Option.some.inj (tip_inj r _ eq))

theorem gate_wire (r : Ready L) (left : gateAt L b g x) (right : wireAt L b j x) : False := by
  rcases left with a|⟨i,rfl,rfl⟩
  · exact r.clear _ _ _ right.track a
  exact right.elim (tip_off r _ _ _) (tip_cross r _ _ _)

theorem place_unique (r : Ready L) (b : Bool) (u v : Units T C X) (x : Cell)
    (left : place L b u x) (right : place L b v x) : u=v := by
  rcases u with g|i <;> rcases v with k|j
  · exact congrArg Sum.inl (gate_unique r left right)
  · exact False.elim (gate_wire r left right)
  · exact False.elim (gate_wire r right left)
  exact congrArg Sum.inr (r.only i j _ (wireAt.track left) (wireAt.track right))

#print axioms Root
#print axioms track_mem
#print axioms tip_inj
#print axioms tip_off
#print axioms tip_cross
#print axioms place_unique

-- MARKER
end MDCalls
