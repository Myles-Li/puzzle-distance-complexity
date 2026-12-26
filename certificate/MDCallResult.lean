-- SPDX-License-Identifier: MIT
-- 从完整的局部走法表得到全局选择，反向从选择构造各门真实走法。
-- 反读用 read 函数，不猜测模式或门的访问次序。
import MDCallWords
import MDVResult
namespace MDCalls
open MDFlow MDScene MDVisit
variable {T C X : Type} [DecidableEq T]
  {guard : T} {mounts : Node T C X → Mount}

theorem well (guard : T) (mounts : Node T C X → Mount) (g : Node T C X) :
    Well (mounted guard mounts g) := by
  rcases g with (t|c|x)
  · by_cases eq : t=guard
    · simp only [mounted,piece,if_pos eq]
      exact well_backup _
    simp only [mounted,piece,if_neg eq]
    exact well_tap _
  · exact well_clock _
  exact well_cross _

theorem mass (guard : T) (mounts : Node T C X → Mount) (g : Node T C X) :
    amount (mounted guard mounts g).tiles =
      (match g with | .inr (.inl _) => 4 | _ => 8) := by
  rcases g with (t|c|x)
  · by_cases eq : t=guard
    · simp only [mounted,piece,if_pos eq]
      exact backup_cost _
    simp only [mounted,piece,if_neg eq]
    exact tap_cost _
  · exact clock_cost _
  exact cross_cost _

variable [DecidableEq C] [DecidableEq X]
  {w : Wire T C} {s : Split w X} {L : Layout s}
  {cs : Calls T C X} {ρ : T → Bool} {xs : List (Mark T C X)}

theorem Installed.legal (h : Installed L guard mounts) (same : Matched cs) (g : Node T C X) :
    Legal (mounted guard mounts g) (localWord L g cs) ↔
      Legal (piece guard g) (rawWord guard g cs) := by
  rw [h.local_eq same,mounted,mount_legal_iff]

theorem Installed.extra (h : Installed L guard mounts) (same : Matched cs) (g : Node T C X) :
    Extra (mounted guard mounts g) (localWord L g cs) ↔
      Extra (piece guard g) (rawWord guard g cs) := by
  rw [h.local_eq same,mounted,mount_extra_iff]

theorem read_valid (h : ∀ g : Node T C X, Legal (piece guard g) (rawWord guard g cs)) :
    read guard cs guard=false ∧ ∀ g,rawWord guard g cs∈choices guard (read guard cs) g := by
  have safe := h (.inl guard)
  simp only [piece,if_pos rfl] at safe
  have safe := backup_iff.mp safe
  have zero : read guard cs guard=false := read_tap (by simpa [backupWords] using safe)
  refine ⟨zero,?_⟩
  intro g
  have table := h g
  rcases g with (t|c|x)
  · by_cases eq : t=guard
    · subst t
      simpa [choices,zero] using safe
    simp only [piece,if_neg eq,tap_iff] at table
    obtain ⟨b,mem⟩ := table
    have eqb : read guard cs t=b := read_tap (by simpa [tapWords,eq] using mem)
    simpa [choices,eqb,eq] using mem
  · simpa [piece,choices,clock_iff] using table
  exact cross_iff.mp table

theorem decode (h : Installed L guard mounts) (run : Run s.next none cs) (same : Matched cs)
    (legal : ∀ g,Legal (mounted guard mounts g) (localWord L g cs)) :
    read guard cs guard=false ∧ WideValid s (read guard cs) (cs.map Prod.fst) ∧
      cs=build (read guard cs) (cs.map Prod.fst) := by
  obtain ⟨zero,ok⟩ := read_valid (fun g => (h.legal same g).mp (legal g))
  exact ⟨zero,realize run same ok⟩

theorem valid (h : Installed L guard mounts) (run : Run s.next none cs) (same : Matched cs)
    (legal : ∀ g,Legal (mounted guard mounts g) (localWord L g cs)) :
    ∃ ρ, ρ guard=false ∧ WideValid s ρ (cs.map Prod.fst) := by
  obtain ⟨zero,v,_⟩ := decode h run same legal
  exact ⟨_,zero,v⟩

theorem operate (h : Installed L guard mounts) (v : WideValid s ρ xs) (g : Node T C X) :
    Works L guard mounts (ρ guard) (build ρ xs) g := by
  have table := complete v guard g
  have same := build_matched ρ xs
  rw [Works]
  rcases g with (t|c|x)
  · by_cases eq : t=guard
    · subst t
      cases b : ρ guard
      · simp only [Bool.false_and,Bool.false_eq_true,if_false]
        apply (h.legal same _).mpr
        simp only [piece,if_pos rfl]
        exact backup_iff.mpr (by simpa [choices,b] using table)
      simp
      apply (h.extra same _).mpr
      simp only [piece,if_pos rfl]
      exact backup_paid (by simpa [choices,b] using table)
    simp [eq]
    apply (h.legal same _).mpr
    simp only [piece,if_neg eq]
    exact tap_iff.mpr ⟨ρ t,by simpa [choices,eq] using table⟩
  · simp
    exact (h.legal same _).mpr (clock_iff.mpr (by simpa [choices] using table))
  simp
  exact (h.legal same _).mpr (cross_iff.mpr table)

theorem forward (h : Installed L guard mounts) (v : WideValid s ρ xs) :
    Run s.next none (build ρ xs) ∧ Matched (build ρ xs) ∧
      ∀ g, Works L guard mounts (ρ guard) (build ρ xs) g :=
  ⟨build_run v.route,build_matched ρ xs,operate h v⟩

theorem possible (h : Installed L guard mounts) :
    (∃ cs,Run s.next none cs ∧ Matched cs ∧
      ∀ g,Legal (mounted guard mounts g) (localWord L g cs)) ↔
      WidePossible s guard false := by
  constructor
  · rintro ⟨cs,run,same,legal⟩
    obtain ⟨ρ,zero,v⟩ := valid h run same legal
    exact ⟨ρ,_,v,zero⟩
  rintro ⟨ρ,xs,v,zero⟩
  obtain ⟨run,same,ok⟩ := forward h v
  exact ⟨_,run,same,fun g => by simpa [Works,zero] using ok g⟩

#print axioms well
#print axioms mass
#print axioms Installed.legal
#print axioms Installed.extra
#print axioms read_valid
#print axioms decode
#print axioms valid
#print axioms operate
#print axioms forward
#print axioms possible

-- MARKER
end MDCalls
