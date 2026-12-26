-- SPDX-License-Identifier: MIT
-- 标记边与保底根。给出同时选择任意多个管时的等价式，不要求每位均可自由切换。
import Cubic
namespace DirectedTRVB
open Marked Hub Tube CutTree Junction Cubic
variable {W I : Type} [DecidableEq W] (e : Enum W) (d : Digraph W)
    (b : Bool) (cost : Nat → Nat)

def tagged (m : I → Edge W) (z : I × Bool) : Nat :=
  idHub e (arc (pins m z))

theorem label_choice (a : Hub W) : ∃ i, physicalPipe e b a = virtualPipe e i := by
  unfold physicalPipe
  split
  · exact ⟨true,rfl⟩
  · exact ⟨false,rfl⟩

theorem pipe_inj (a : Hub W) : Injective (physicalPipe e b a) := by
  obtain ⟨i,hi⟩ := label_choice e b a
  rw [hi]
  exact virtual_inj e i

theorem common_label (a : Hub W) (t : Tube W) (ne : t ≠ cut) :
    physicalPipe e b a t = virtualPipe e false t := by
  obtain ⟨i,hi⟩ := label_choice e b a
  simp [hi,virtualPipe,ne]

theorem split_label (i : Bool) (a : Hub W) :
    Q i ∈ (net e d b cost).legs (idHub e a) ↔ a = arc (tip b i) := by
  constructor
  · intro h
    rw [net,encoded] at h
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp h
    have same : t = cut := by
      apply Classical.byContradiction
      intro ne
      rw [common_label e b a t ne] at eq
      by_cases r : t = root
      · cases i <;> simp [r,virtualPipe,P,Q] at eq
      · have hr := not_Q e i
        apply hr
        exact List.mem_map.mpr ⟨t,(ordinary_iff _ _).mpr ⟨r,ne⟩,
          by simpa [virtualPipe,r,ne] using eq⟩
    subst t
    rcases (cut_pair d b a).mp ht with hh | hh
    · subst a
      rw [tip_tag] at eq
      cases i
      · rfl
      · simp [virtualPipe,cut,root,Q] at eq
    · subst a
      rw [tip_tag] at eq
      cases i
      · simp [virtualPipe,cut,root,Q] at eq
      · rfl
  · rintro rfl
    exact (tip_legs e d b i cost).2

def tagPipe (m : I → Edge W) (j : I) :=
  virtualPipe e false (direct (m j).1 true)

theorem arc_incidence (v : V W) (s : Bool) (a : Hub W) :
    virtualPipe e false (direct v s) ∈ (net e d b cost).legs (idHub e a) ↔
      ∃ i, a = arc (port d v s i) := by
  rw [net,encoded,←direct_iff,List.mem_map]
  have same := common_label e b a (direct v s) (by simp [cut])
  constructor
  · rintro ⟨t,ht,eq⟩
    exact (pipe_inj e b a (eq.trans same.symm)) ▸ ht
  · exact fun h => ⟨_,h,same⟩

theorem pin_ids {m : I → Edge W} (sources : Injective (fun i => (m i).1)) :
    Injective (tagged e m) := by
  intro p q h
  exact pins_disjoint sources (Hub.arc.inj (hub_inj e h))

theorem pipe_ids {m : I → Edge W} (sources : Injective (fun i => (m i).1)) :
    Injective (tagPipe e m) := by
  intro p q h
  exact sources (Tube.direct.inj (virtual_inj e false h)).1

theorem pin_wire (m : I → Edge W) (j : I) (a : Hub W) :
    tagPipe e m j ∈ (net e d b cost).legs (idHub e a) ↔
      ∃ s, a = arc (pins m (j,s)) := by
  unfold tagPipe
  rw [arc_incidence]
  cases h : m j with
  | mk v t =>
    have existsBool (R : Bool → Prop) : (∃ i, R i) ↔ R false ∨ R true := by
      constructor
      · rintro ⟨i,hi⟩
        cases i
        · exact Or.inl hi
        · exact Or.inr hi
      · rintro (hf|ht)
        · exact ⟨false,hf⟩
        · exact ⟨true,ht⟩
    cases t <;> simp [port,pins,h,partner,existsBool,or_comm]

theorem active_pin (m : I → Edge W) (j : I) (away : (m j).1 ≠ none) :
    tagPipe e m j ∈ rest e ∧ tagPipe e m j ≠ P ∧ ∀ i, tagPipe e m j ≠ Q i := by
  have mem : tagPipe e m j ∈ rest e := by
    let t : Tube W := direct (m j).1 true
    have r : t ≠ root := fun q => away (Tube.direct.inj q).1
    have c : t ≠ cut := by simp [t,cut]
    exact List.mem_map.mpr ⟨t,(ordinary_iff e _).mpr ⟨r,c⟩,
      by change idPipe e t = virtualPipe e false t; simp [virtualPipe,r,c]⟩
  exact ⟨mem,fun he => not_P e (he ▸ mem),fun i he => not_Q e i (he ▸ mem)⟩

def Selected (m : I → Edge W) (xs : I → Bool) (vs : List Nat) :=
  ∀ j s, tagged e m (j,s) ∈ vs ↔ s = xs j

def Labelled (b i : Bool) (m : I → Edge W) (xs : I → Bool)
    (p : Link W → Bool) : Prop :=
  p (.free (outer b)) = !i ∧ ∀ j, p (.free (m j)) = !(xs j)

theorem pins_value {k : Edge W → Bool} (ho : Out k) (m : I → Edge W)
    (xs : I → Bool) (val : ∀ j, k (m j) = !(xs j)) (j : I) (s : Bool) :
    k (pins m (j,s)) = true ↔ s = xs j := by
  cases s
  · change k (m j) = true ↔ false = xs j
    rw [val]
    cases xs j <;> decide
  · change k (partner (m j)) = true ↔ true = xs j
    rw [out_not ho,val]
    cases xs j <;> decide

variable {e d b cost} {i : Bool} {vs : List Nat} {m : I → Edge W}
    {xs : I → Bool} {p : Link W → Bool}

def values (e : Enum W) (m : I → Edge W) (vs : List Nat) (j : I) :=
  !(readArcs e vs (m j))

theorem read_together (tr : Tree (net e d b cost) (remaining e i) vs)
    (m : I → Edge W) :
    Selected e m (values e m vs) vs := by
  intro j s
  unfold tagged
  rw [read_iff]
  exact pins_value (reverse tr).1.1 m (values e m vs) (by intro a; simp [values]) j s

theorem extract (tr : Tree (net e d b cost) (remaining e i) vs)
    (lab : Selected e m xs vs) :
    Hamilton d (insert (readArcs e vs)) ∧ Labelled b i m xs (insert (readArcs e vs)) := by
  refine ⟨restore (reverse tr).1,(reverse tr).2.1,?_⟩
  intro j
  have sel : idHub e (arc (m j)) ∈ vs ↔ false = xs j := lab j false
  rw [read_iff] at sel
  change readArcs e vs (m j) = !(xs j)
  cases h : readArcs e vs (m j) <;> cases h' : xs j <;> simp_all

theorem construct (e : Enum W) (cost : Nat → Nat) (h : Hamilton d p)
    (lab : Labelled b i m xs p) :
    ∃ vs, Tree (net e d b cost) (remaining e i) vs ∧
      vs.length = count e ∧ Selected e m xs vs ∧
      (∀ x, idHub e (arc x) ∈ vs ↔ p (.free x) = true) := by
  have hc := compress h
  obtain ⟨ws,tr,len,mem⟩ := forward (b := b) (i := i) e cost hc lab.1
  refine ⟨ws,tr,len,?_,fun x => mem (arc x)⟩
  intro j s
  exact (mem _).trans (pins_value hc.1 m xs lab.2 j s)

theorem cubic_tree (e : Enum W) (d : Digraph W) (b i : Bool)
    (cost : Nat → Nat) (m : I → Edge W) (xs : I → Bool) :
    (∃ p, Hamilton d p ∧ Labelled b i m xs p) ↔
    ∃ vs, Tree (net e d b cost) (remaining e i) vs ∧
       vs.length = count e ∧ Selected e m xs vs := by
  constructor
  · rintro ⟨p,h,lab⟩
    obtain ⟨vs,tr,len,mem,_⟩ := construct e cost h lab
    exact ⟨vs,tr,len,mem⟩
  · rintro ⟨vs,tr,_,mem⟩
    exact ⟨_,extract tr mem⟩

end DirectedTRVB

