-- SPDX-License-Identifier: MIT
-- 给出所有管的两端表，无需反枚举所有交口。只有根半管为单端。
import TRVBLegs
namespace DirectedTRVB
open Hub Tube Junction
variable {W : Type} [DecidableEq W] (e : Enum W) (d : Digraph W)
    (b : Bool) (cost : Nat → Nat)

def ends : Tube W → Bool → Hub W
  | direct v s, i => arc (port d v s i)
  | twin s, i => arc (port d none s i)
  | spoke w s i, j => if j then arc (port d (some w) s i) else q w s
  | center w, i => q w i
  | tooth w s, i => if i then p w s else q w s
  | rail w _, i => p w i

theorem different (t : Tube W) : ends d t false ≠ ends d t true := by
  intro h
  cases t with
  | direct v s => exact Bool.noConfusion (port_inj d (s := s) (v := v) (i := false)
      (j := true) (Hub.arc.inj h))
  | twin s => exact Bool.noConfusion (port_inj d (s := s) (v := none) (i := false)
      (j := true) (Hub.arc.inj h))
  | _ => simp [ends] at h

theorem twin_iff (a : Hub W) (s : Bool) :
    twin s ∈ arms d a ↔ ∃ i, a = arc (port d none s i) := by
  constructor
  · intro h
    cases a with
    | p | q => simp [arms] at h
    | arc x =>
      have ex : x.1 = none ∧ s = true ∨ d.target x = none ∧ s = false := by
        cases u : x.1 <;> cases v : d.target x <;> cases s <;>
          simp [arms,u,v,attach] at h ⊢ <;> assumption
      rcases ex with ⟨u,rfl⟩ | ⟨v,rfl⟩
      · exact ⟨x.2,congrArg arc (Prod.ext u rfl)⟩
      · exact ⟨d.slot x,by rw [←v]; exact congrArg arc (d.back x).symm⟩
  · rintro ⟨i,rfl⟩
    exact attach_mem d none s i

theorem spoke_iff (a : Hub W) (w : W) (s i : Bool) :
    spoke w s i ∈ arms d a ↔ a = q w s ∨ a = arc (port d (some w) s i) := by
  constructor
  · intro h
    cases a with
    | p => simp [arms] at h
    | q v t =>
      cases i <;> simp [arms,eq_comm] at h <;> simp [h]
    | arc x =>
      have ex : (x.1 = some w ∧ s = true ∧ x.2 = i) ∨
          (d.target x = some w ∧ s = false ∧ d.slot x = i) := by
        cases u : x.1 <;> cases v : d.target x <;> cases s <;>
          simp [arms,u,v,attach] at h ⊢
        all_goals exact ⟨h.1.symm,h.2.symm⟩
      right
      rcases ex with ⟨u,rfl,rfl⟩ | ⟨v,rfl,rfl⟩
      · exact congrArg arc (Prod.ext u rfl)
      · change arc x = arc (d.entering (some w) (d.slot x))
        rw [←v,d.back]
  · rintro (rfl | rfl)
    · cases i <;> simp [arms]
    · exact attach_mem d (some w) s i

theorem center_iff (a : Hub W) (w : W) :
    center w ∈ arms d a ↔ ∃ i, a = q w i := by
  cases a with
  | q | p => simp [arms,eq_comm]
  | arc x => cases u : x.1 <;> cases v : d.target x <;> simp [arms,u,v,attach]

theorem bool_exists (R : Bool → Prop) : (∃ i, R i) ↔ R false ∨ R true := by
  constructor
  · rintro ⟨i,hi⟩
    cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

theorem endpoints (a : Hub W) (t : Tube W) :
    t ∈ arms d a ↔ a = ends d t false ∨ a = ends d t true := by
  cases t with
  | direct v s => exact (direct_iff d _ _ _).trans (bool_exists _)
  | twin s => exact (twin_iff d _ _).trans (bool_exists _)
  | spoke w s i => exact spoke_iff d a w s i
  | center w => exact (center_iff d _ _).trans (bool_exists _)
  | tooth w s => exact (tooth_iff d _ _ _).trans or_comm
  | rail w i => exact (rail_iff d _ _ _).trans (bool_exists _)

def label (t : Tube W) := virtualPipe e false t

theorem label_known (t : Tube W) (ne : t ≠ cut) : label e t = P ∨ label e t ∈ rest e := by
  by_cases r : t = root
  · left
    simp [label,virtualPipe,r]
  · right
    exact List.mem_map.mpr ⟨t,(ordinary_iff _ _).mpr ⟨r,ne⟩,
      by simp [label,virtualPipe,r,ne]⟩

theorem pin_at {t : Tube W} (ne : t ≠ cut) (a : Hub W) :
    label e t ∈ (net e d b cost).legs (idHub e a) ↔
      a = ends d t false ∨ a = ends d t true := by
  rw [net,encoded,List.mem_map,←endpoints]
  have same := common_label e b a t ne
  constructor
  · rintro ⟨u,hu,eq⟩
    have he : u = t := pipe_inj e b a (eq.trans same.symm)
    exact he ▸ hu
  · exact fun h => ⟨t,h,same⟩

theorem P_at (a : Hub W) : P ∈ (net e d b cost).legs (idHub e a) ↔
    a = arc (tip b false) ∨ a = arc (tip b true) := by
  have eq : label e (root : Tube W) = P := by simp [label,virtualPipe]
  rw [←eq,pin_at e d b cost (by simp [root,cut])]
  cases b
  · exact or_comm
  · rfl

theorem all_labels (j : Nat) (mem : j ∈ ids e) :
    (∃ i, j = Q i) ∨ ∃ t : Tube W, t ≠ cut ∧ label e t = j := by
  simp only [ids,List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | h
  · exact Or.inr ⟨root,by simp [root,cut],by simp [label,virtualPipe]⟩
  · exact Or.inl ⟨false,rfl⟩
  · exact Or.inl ⟨true,rfl⟩
  · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp h
    obtain ⟨nr,nc⟩ := (ordinary_iff e t).mp mt
    exact Or.inr ⟨t,nc,by simp [label,virtualPipe,nr,nc]⟩

theorem exactly_two {t : Tube W} (ne : t ≠ cut) (j : Nat) :
    label e t ∈ (net e d b cost).legs j ↔
      j = idHub e (ends d t false) ∨ j = idHub e (ends d t true) := by
  have normal : ∀ v, v = idHub e (ends d t false) ∨ v = idHub e (ends d t true) →
      label e t ∈ (net e d b cost).legs v := by
    rintro v (rfl|rfl)
    · exact (pin_at e d b cost ne _).mpr (Or.inl rfl)
    · exact (pin_at e d b cost ne _).mpr (Or.inr rfl)
  refine ⟨?_,normal j⟩
  intro mem
  cases eq : atPos (hubs e) j with
  | none => simp [net,encode,eq] at mem
  | some a =>
    have hj : idHub e a = j := at_inverse (hubs_clean e) eq
    subst j
    exact ((pin_at e d b cost ne a).mp mem).imp (congrArg (idHub e)) (congrArg (idHub e))

#print axioms exactly_two
end DirectedTRVB

