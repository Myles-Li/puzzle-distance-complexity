-- SPDX-License-Identifier: MIT
-- 精确步字的等价性。右边不需要另给长度条件，下降和归位已蕴涵它。
import MDRealProof
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace MDJoin
open MDVisit ClearRows Parking Belt.Reversed OptimalSearch
variable {n k : Nat} {s t : Stock} {a b c z : Cell} {w : Word} {X Y : Normal n}

theorem Sim.saving (h : Sim s a X) (edge : RealEdge n X Y)
    (stop : Y.2=turn n b) (hit : (b,z)∈s) (less : md a z+1=md b z) :
    Geo.score n X=Geo.score n Y+1 := by
  obtain ⟨i,hi,beq⟩ := h.rep hit
  have m := beq.trans stop.symm
  have aeq : Y.1 i=turn n a := by rw [edge.2.2.2.1,scatter,if_pos m,h.blank]
  let A := Geo.weight (rowGoal n) X
  let B := Geo.weight (rowGoal n) Y
  have same (j : Number n) (diff : j≠i) : A j=B j := by
    have off : X.1 j≠Y.2 := fun e => diff (edge.1.unique _ _ (e.trans m.symm))
    simp [A,B,Geo.weight,edge.2.2.2.1,scatter,off]
  have q := Belt.transfer A B _ (Geo.clean_labels n) i (Geo.complete_labels n i) same
  change Geo.score n X+B i=Geo.score n Y+A i at q
  have gain : B i+1=A i := by
    change Geo.md (cell n i) (Y.1 i)+1=Geo.md (cell n i) (X.1 i)
    rw [aeq,beq,←turn_home n i,turn_md,turn_md,hi]
    exact less
  omega

theorem Sim.length (h : Sim s a X) (tr : Trail a w (0,0))
    (p : Play false s w t) (done : Settled t) : w.length=Geo.score n X := by
  induction p generalizing X a with
  | nil =>
    cases tr
    rw [h.done done,Geo.zero_score]
    rfl
  | cons act _ ih =>
    cases tr with
    | cons tail =>
      obtain ⟨near,_,z,hit,less⟩ := act
      obtain ⟨Y,e,stop,ok⟩ := h.slide near hit
      have change := h.saving e stop hit (less.resolve_left (by decide))
      rw [List.length_cons,ih ok tail done,change]

theorem BoardOK.strict_length (h : BoardOK n s) (tr : Trail (0,0) w (0,0))
    (p : Play false s w t) (done : Settled t) :
    w.length=amount s := (h.sim.length tr p done).trans h.score

theorem BoardOK.word_iff (h : BoardOK n s) (w : Word) :
    (Follows n (board n s) w (rowGoal n) ∧ w.length=amount s) ↔
    (Trail (0,0) w (0,0) ∧ ∃ t, Play false s w t ∧ Settled t) := by
  constructor
  · exact fun e => h.reverse_word e.1 e.2
  rintro ⟨tr,t,p,done⟩
  exact ⟨h.forward_word tr p done,h.strict_length tr p done⟩

theorem BoardOK.decision (h : BoardOK n s) :
    (∃ k, k≤amount s ∧ Walk (RealEdge n) (board n s) k (rowGoal n)) ↔
    (∃ w t, Trail (0,0) w (0,0) ∧ Play false s w t ∧ Settled t) := by
  constructor
  · rintro ⟨k,le,P⟩
    obtain ⟨r,eq⟩ := h.parity P
    obtain ⟨w,t,_,p⟩ := (h.reverse P).2 (by omega)
    exact ⟨w,t,p⟩
  rintro ⟨w,t,tr,p,done⟩
  exact ⟨w.length,Nat.le_of_eq (h.strict_length tr p done),(h.forward_word tr p done).walk⟩
end MDJoin

namespace MDJoin
open MDVisit Parking Belt.Reversed OptimalSearch
variable {n : Nat} {s t : Stock} {w : Word}

-- 已有 M+2 的保底解时，最优长度只能是 M 或 M+2。
theorem BoardOK.two_choices (h : BoardOK n s) (tr : Trail (0,0) w (0,0))
    (p : Play true s w t) (done : Settled t) (len : w.length=amount s+2) :
    let A := board n s
    let G := rowGoal n
    (Exact (RealEdge n) A G (amount s) ∧
      ∃ w t, Trail (0,0) w (0,0) ∧ Play false s w t ∧ Settled t) ∨
    (Exact (RealEdge n) A G (amount s+2) ∧
      ¬∃ w t, Trail (0,0) w (0,0) ∧ Play false s w t ∧ Settled t) := by
  dsimp only
  by_cases yes : ∃ w t, Trail (0,0) w (0,0) ∧ Play false s w t ∧ Settled t
  · obtain ⟨k,le,q⟩ := h.decision.mpr yes
    obtain ⟨r,eq⟩ := h.parity q
    refine .inl ⟨⟨by rwa [show amount s=k by omega],?_⟩,yes⟩
    intro j run
    obtain ⟨i,steps⟩ := h.parity run
    omega
  refine .inr ⟨⟨len ▸ h.forward tr p done,?_⟩,yes⟩
  intro j run
  obtain ⟨i,steps⟩ := h.parity run
  have large : ¬j≤amount s := fun le => yes (h.decision.mp ⟨j,le,run⟩)
  omega
end MDJoin
#print axioms MDJoin.BoardOK.strict_length
#print axioms MDJoin.BoardOK.word_iff
#print axioms MDJoin.BoardOK.decision
#print axioms MDJoin.BoardOK.two_choices
