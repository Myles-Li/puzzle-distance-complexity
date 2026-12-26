-- SPDX-License-Identifier: MIT
import MDVMount
import MDWell
/-!
静态核验。位移上限为二，故开区间非空时中点必同时邻接两端。
枚举起点四邻足以核验所有中点，包括时序门的固定保护格。
-/
namespace MDVisit
set_option maxHeartbeats 1200000

variable {p : Piece} {x y z : Cell} {s t : List Cell}

def unique : List Cell → Bool
  | [] => true
  | x::xs => decide (x∉xs) && unique xs

def same (s t : List Cell) :=
  s.all (fun x => decide (x∈t)) && t.all (fun x => decide (x∈s))

def apart (s t : List Cell) := s.all (fun x => decide (x∉t))

def neighbors (x : Cell) : List Cell :=
  [(x.1+1,x.2),(x.1-1,x.2),(x.1,x.2+1),(x.1,x.2-1)]

def shortCheck (p : Piece) (t : Cell × Cell) :=
  decide (md t.1 t.2≤2) && (neighbors t.1).all (fun y =>
    decide (md t.1 t.2=2 → md y t.2=1 → y∈p.core))

def safe (p : Piece) :=
  same (p.tiles.map Prod.fst) (p.core++p.outs) &&
  same (p.tiles.map Prod.snd) (p.core++p.ins) &&
  unique (p.tiles.map Prod.fst) && unique (p.tiles.map Prod.snd) &&
  unique p.core && unique p.ins && unique p.outs && p.tiles.all (shortCheck p) &&
  apart p.ins p.outs && apart p.ins p.core && apart p.outs p.core

theorem unique_ok (h : unique s=true) : MDScene.Fresh s := by
  induction s with
  | nil => trivial
  | cons x s ih =>
    simp only [unique,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1,ih h.2⟩

theorem same_ok (h : same s t=true) (x : Cell) : x∈s ↔ x∈t := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1 x,h.2 x⟩

theorem apart_ok (h : apart s t=true) (x : Cell) : x∈s → x∉t := by
  simp only [apart,List.all_eq_true,decide_eq_true_eq] at h
  exact h x

theorem md_pos (ne : x≠y) : 0<md x y := by
  have : ¬(x.1=y.1 ∧ x.2=y.2) := fun h => ne (Prod.ext h.1 h.2)
  unfold md; omega

theorem neighbor (h : md x y=1) : y∈neighbors x := by
  obtain ⟨a,b⟩ := y
  simp [neighbors]
  unfold md at h
  omega

theorem safe_ok (h : safe p=true) : Well p := by
  simp only [safe,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨src,dst⟩,a⟩,b⟩,c⟩,d⟩,e⟩,checks⟩,f⟩,g⟩,k⟩ := h
  simp only [List.all_eq_true,shortCheck,Bool.and_eq_true,decide_eq_true_eq] at checks
  refine ⟨same_ok src,same_ok dst,unique_ok a,unique_ok b,unique_ok c,unique_ok d,
    unique_ok e,fun x z m => (checks (x,z) m).1,?_,apart_ok f,apart_ok g,apart_ok k⟩
  intro x z m y mid first last
  have sm : md x z≤2 := (checks (x,z) m).1
  have := md_pos (Ne.symm first)
  have := md_pos last
  exact (checks (x,z) m).2 y (neighbor (by change md x y=1; omega))
    (by change md x z=2; omega) (by change md y z=1; omega)

theorem tap_well : Well tap := safe_ok (by decide)
theorem backup_well : Well backup := safe_ok (by decide)
theorem clock_well : Well clock := safe_ok (by decide)
theorem cross_well : Well cross := safe_ok (by decide)


namespace Mount
variable (m : Mount)

theorem fresh (h : MDScene.Fresh s) : MDScene.Fresh (s.map m.atCell) := by
  induction s with
  | nil => trivial
  | cons x xs ih => exact ⟨mt (m.inside _ _).mp h.1,ih h.2⟩

theorem disjoint (h : ∀ a, a∈s → a∉t) (x : Cell) :
    x∈s.map m.atCell → x∉t.map m.atCell := by
  intro mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  exact mt (m.inside _ _).mp (h _ ha)

theorem source_map (s : Stock) :
    (m.map s).map Prod.fst=(s.map Prod.fst).map m.atCell := by
  simp [map,List.map_map,Function.comp_def,pair]

theorem target_map (s : Stock) :
    (m.map s).map Prod.snd=(s.map Prod.snd).map m.atCell := by
  simp [map,List.map_map,Function.comp_def,pair]

theorem same_map {xs : List Cell} (h : ∀ a, a∈xs ↔ a∈s++t) (x : Cell) :
    x∈xs.map m.atCell ↔ x∈s.map m.atCell++t.map m.atCell := by
  rw [←List.map_append]
  simp only [List.mem_map,h]

theorem well (h : Well p) : Well (m.install p) := by
  have src : (m.install p).tiles.map Prod.fst=(p.tiles.map Prod.fst).map m.atCell :=
    m.source_map _
  have dst : (m.install p).tiles.map Prod.snd=(p.tiles.map Prod.snd).map m.atCell :=
    m.target_map _
  refine ⟨by rw [src]; exact m.same_map h.source,by rw [dst]; exact m.same_map h.target,
    by rw [src]; exact m.fresh h.sourceFresh,by rw [dst]; exact m.fresh h.targetFresh,
    m.fresh h.coreFresh,m.fresh h.inFresh,m.fresh h.outFresh,?_,?_,
    m.disjoint h.inOut,m.disjoint h.inCore,m.disjoint h.outCore⟩
  · intro x z mem
    obtain ⟨⟨a,b⟩,ab,eq⟩ := List.mem_map.mp mem
    cases eq
    rw [m.metric]; exact h.short a b ab
  intro x z mem y mid left right
  obtain ⟨⟨a,b⟩,ab,eq⟩ := List.mem_map.mp mem
  cases eq
  rw [←m.placed y] at mid left right ⊢
  rw [m.metric,m.metric,m.metric] at mid
  exact (m.inside _ _).mpr (h.middle a b ab _ mid (mt (congrArg _) left) (mt (congrArg _) right))

end Mount

theorem well_tap (m : Mount) : Well (m.install tap) := m.well tap_well
theorem well_backup (m : Mount) : Well (m.install backup) := m.well backup_well
theorem well_clock (m : Mount) : Well (m.install clock) := m.well clock_well
theorem well_cross (m : Mount) : Well (m.install cross) := m.well cross_well

#print axioms well_tap
#print axioms well_backup
#print axioms well_clock
#print axioms well_cross

end MDVisit
