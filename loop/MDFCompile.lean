-- SPDX-License-Identifier: MIT
-- 编译定理、保底字和精确门数。
import MDFInput
import MDFSubdivision
namespace MDFlow.Input
open DirectedTRVB

theorem parse {cs : Raw} (h : Three cs) : (triple cs).Sat ↔ Sat cs := by
  constructor
  · rintro ⟨f,m⟩
    obtain ⟨_,d⟩ := m none
    change f (dummy cs)=true at d
    refine ⟨fun x => f (entry x (names cs)),?_⟩
    intro c a
    obtain ⟨j,w⟩ := List.mem_iff_get.mp a
    obtain ⟨p,e⟩ := m (some j)
    change f (padded cs (cs.get j) p).1=(padded cs (cs.get j) p).2 at e
    rw [w] at e
    cases c with
    | nil => cases p <;> simp [padded,d] at e
    | cons x xs =>
      obtain ⟨l,t,k⟩ := unpad cs x xs p
      rw [k] at e
      exact ⟨l,t,e⟩
  · rintro ⟨v,m⟩
    refine ⟨fill v (names cs),?_⟩
    intro j
    cases j with
    | none =>
      refine ⟨.a,?_⟩
      change fill v (names cs) (dummy cs)=true
      have t : (names cs).get? (names cs).length=none := List.get?_eq_none.mpr (Nat.le_refl _)
      simp [fill,dummy,t]
    | some j =>
      have u := List.get_mem cs j.val j.isLt
      obtain ⟨l,t,k⟩ := m _ u
      obtain ⟨p,w⟩ := padding (cs:=cs) (h _ u) t
      refine ⟨p,?_⟩
      change fill v (names cs) (padded cs (cs.get j) p).1=(padded cs (cs.get j) p).2
      rw [w]
      simp [encode,fill,accurate _ _ (present u t),k]

abbrev T (cs : Raw) := Control (Atom cs) (Row cs)
abbrev C (cs : Raw) := Test (Atom cs) (Row cs)

def net (cs : Raw) : Net (T cs) (C cs) := (triple cs).net
def modes (cs : Raw) : T cs → Bool := Triple.fallback
def trace (cs : Raw) := (triple cs).trace

theorem equivalent {cs : Raw} (h : Three cs) : Possible (net cs) false ↔ Sat cs :=
  (triple cs).equivalent.trans (parse h)

theorem backup (cs : Raw) :
    Valid (net cs) (modes cs) (trace cs) ∧ modes cs (net cs).guard=true :=
  (triple cs).backup

def taps (cs : Raw) := (net cs).taps.seq.length
def clocks (cs : Raw) := (net cs).clocks.seq.length
def width (cs : Raw) := 3*taps cs+2*clocks cs+1

theorem exact_size (cs : Raw) :
    taps cs=6*(names cs).length+2*cs.length+9 ∧
    clocks cs=2*(names cs).length+cs.length+3 ∧
    width cs=22*(names cs).length+8*cs.length+34 := by
  have i : (triple cs).atoms.seq.length=(names cs).length+1 := finite_size _
  have j : (triple cs).clauses.seq.length=cs.length+1 := by
    change (optional (finite cs.length)).seq.length=_
    rw [optional_size,finite_size]
  have k : clocks cs=2*(names cs).length+cs.length+3 := by
    change (union (triple cs).clauses (double (triple cs).atoms)).seq.length=_
    rw [union_size,double_size,i,j]
    omega
  have t : taps cs=6*(names cs).length+2*cs.length+9 := by
    change (triple cs).schema.taps.seq.length=_
    rw [Schema.taps_size]
    change (optional (double (triple cs).atoms)).seq.length+2*clocks cs=_
    rw [optional_size,double_size,i,k]
    omega
  exact ⟨t,k,by unfold width;omega⟩

theorem linear {cs : Raw} (h : Three cs) :
    taps cs≤20*cs.length+9 ∧ clocks cs≤7*cs.length+3 ∧ width cs≤74*cs.length+34 := by
  have a := names_size h
  obtain ⟨i,j,k⟩ := exact_size cs
  omega

#print axioms equivalent
#print axioms backup
#print axioms linear
end MDFlow.Input
