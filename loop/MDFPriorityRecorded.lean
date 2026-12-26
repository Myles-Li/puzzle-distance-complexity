-- SPDX-License-Identifier: MIT
-- 只需一次旧网络的完整访问记录。只比较三个变量层候选，它们的次序在深层展开后不变。
import MDFParsimoniousNet
import MDFCount
namespace MDFlow.Priority
open DirectedTRVB
variable {V C : Type} (S : Schema V C) [DecidableEq V] [DecidableEq C]

theorem origin_in (ρ : Gate V C → Bool) (a : Bool) (s : Selector C) (i : Bool) :
    origin a s i∈child S ρ (origin a s i) := by
  unfold origin
  split <;> exact child_slot S ρ _ _

theorem origin_before (v : V → Bool) (a : Bool) (s : Selector C) {i j : Bool} (h : i≠j) :
    Before (origin a s i) (origin a s j) (S.word (core v)) ↔
      Before (origin a s i) (origin a s j) (spine S v) := by
  have t : gather (child S (core v)) (spine S v)=S.word (core v) := rebuild S (core v)
  have d := (S.route (core v)).clean
  rw [←t] at d ⊢
  exact reflect d (spine_has S _ _ _ _) (spine_has S _ _ _ _)
    (origin_ne _ _ h) (origin_in S _ _ _ _) (origin_in S _ _ _ _)

theorem ahead_origin (v : V → Bool) (a : Bool) (s : Selector C) {i j : Bool} (h : i≠j) :
    ahead (origin a s i) (origin a s j) (S.word (core v))=
      ahead (origin a s i) (origin a s j) (spine S v) := by
  have u := origin_before S v a s h
  rw [←ahead_ok,←ahead_ok] at u
  exact Bool.eq_iff_iff.mpr u

theorem width (ρ : Gate V C → Bool) :
    (S.word ρ).length=3*S.net.taps.seq.length+2*S.net.clocks.seq.length :=
  (enum_length (S.route ρ).clean (S.all_ports ρ)
    (portEnum S.net.taps S.net.clocks)).trans (port_size _ _)

theorem length (v : V → Bool) :
    (word S (assigned S v)).length=3*(net S).taps.seq.length+2*(net S).clocks.seq.length := by
  refine (enum_length (route S _).clean ?_
    (portEnum (net S).taps (net S).clocks)).trans (port_size _ _)
  have m := (checks S _).mpr (assigned_forced S v)
  intro i
  cases i with
  | tap t z => exact contains S _ (present S _ (.tap t z))
  | back t => exact contains S _ (present S _ (.back t))
  | clock c z =>
    rcases c with c|⟨s,i⟩
    · exact contains S _ (present S _ (.clock c z))
    · cases z
      · exact Before.first (m s i)
      · exact Before.second (m s i)

#print axioms ahead_origin
#print axioms length
end MDFlow.Priority
