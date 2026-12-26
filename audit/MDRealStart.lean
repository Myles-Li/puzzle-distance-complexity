-- SPDX-License-Identifier: MIT
-- 补齐所有归位牌以后，每个非空格上恰有一张牌，
-- 空格在行序目标对应的右下角，牌到目标的距离和恰为稀疏表费用。
import MDRealBase
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace MDJoin
open MDVisit MDScene ClearRows Parking Belt.Reversed
variable {n : Nat} {s t : Stock} {x y z u : Cell} {i j : Number n}

theorem BoardOK.destination (h : BoardOK n s) (mem : z∈s.map Prod.snd) :
    inside n z ∧ z≠(0,0) := by
  have src := (h.same _).mpr mem
  exact ⟨h.fit _ src,fun e => h.clear (e ▸ src)⟩

theorem BoardOK.unchanged (h : BoardOK n s) (z : Cell) :
    (locate s z,z)∈s ∨ (z∉s.map Prod.fst ∧ locate s z=z) := by
  rw [h.same]
  exact locate_cases h.targetFresh _

theorem BoardOK.locate_ok (h : BoardOK n s) (i : Number n) :
    inside n (locate s (home n i)) ∧ locate s (home n i)≠(0,0) := by
  rcases h.unchanged (home n i) with moved|⟨_,eq⟩
  · exact h.destination ((h.same _).mp (fst_hit moved))
  rw [eq]; exact home_ok i

theorem BoardOK.locate_inj (h : BoardOK n s) (e : locate s z=locate s u) : z=u := by
  rcases h.unchanged z with moved|⟨free,eq⟩ <;>
    rcases h.unchanged u with hit|⟨off,same⟩
  · rw [e] at moved
    exact src_unique h.sourceFresh moved hit
  · rw [e,same] at moved
    exact False.elim (off (fst_hit moved))
  · rw [← e,eq] at hit
    exact False.elim (free (fst_hit hit))
  exact eq.symm.trans (e.trans same)

theorem BoardOK.full (h : BoardOK n s) (fit : inside n x) (off : x≠(0,0)) :
    ∃ i, locate s (home n i)=x := by
  by_cases mem : x∈s.map Prod.fst
  · obtain ⟨z,m⟩ := fst_case mem
    obtain ⟨f,nz⟩ := h.destination (snd_hit m)
    obtain ⟨i,hi⟩ := home_full f nz
    exact ⟨i,hi ▸ locate_hit h.targetFresh m⟩
  obtain ⟨i,hi⟩ := home_full fit off
  refine ⟨i,?_⟩
  rw [hi]
  exact locate_none (fun e => mem ((h.same x).mpr e))

theorem BoardOK.solid (h : BoardOK n s) : Belt.Solid n (board n s) := by
  refine ⟨⟨?_,fun i => turn_ok.mpr (h.locate_ok i).1,?_,?_⟩,?_⟩
  · have := h.pos
    simp only [InBoard,board]; omega
  · intro i hit
    exact (h.locate_ok i).2 (turn_inj (hit.trans (turn_empty n).symm))
  · intro i j e
    exact home_inj (h.locate_inj (turn_inj e))
  intro p hp ne
  have f : inside n (turn n p) := turn_ok.mp (by rwa [turn_twice])
  have off : turn n p≠(0,0) := by
    intro eq
    have he := congrArg (turn n) eq
    rw [turn_twice,turn_empty] at he
    exact ne he
  obtain ⟨i,hit⟩ := h.full f off
  exact ⟨i,(congrArg (turn n) hit).trans (turn_twice _ _)⟩

theorem weight_eq (n : Nat) (s : Stock) (i : Number n) :
    Geo.weight (rowGoal n) (board n s) i=md (locate s (home n i)) (home n i) := by
  have eq := turn_md n (locate s (home n i)) (home n i)
  rw [turn_home] at eq
  exact eq

theorem BoardOK.short (h : BoardOK n s) (small : ∀ x z, (x,z)∈s → md x z≤2) :
    ∀ i, Geo.weight (rowGoal n) (board n s) i≤2 := by
  intro i
  rw [weight_eq]
  rcases h.unchanged (home n i) with hit|⟨_,eq⟩
  · exact small _ _ hit
  simp [eq,md]

theorem score_stock (fresh : Fresh (s.map Prod.snd))
    (real : ∀ z, z∈s.map Prod.snd → ∃ i, home n i=z) :
    Geo.score n (board n s)=amount s := by
  induction s with
  | nil =>
    have eq : board n []=rowGoal n := by
      apply Prod.ext
      · funext i; simp [board,locate,rowGoal]
      · rfl
    rw [eq,Geo.zero_score]; rfl
  | cons e s ih =>
    obtain ⟨x,z⟩ := e
    rw [List.map_cons,Fresh] at fresh
    rw [List.map_cons] at real
    have prev := ih fresh.2 (fun y mem => real y (List.mem_cons_of_mem _ mem))
    obtain ⟨i,hi⟩ := real z (List.mem_cons_self _ _)
    let F := Geo.weight (rowGoal n) (board n ((x,z)::s))
    let G := Geo.weight (rowGoal n) (board n s)
    have same (j : Number n) (ne : j≠i) : F j=G j := by
      have off : z≠home n j := fun q => ne (home_inj (q.symm.trans hi.symm))
      simp [F,G,weight_eq,locate,off]
    have removed : G i=0 := by
      dsimp only [G]
      rw [weight_eq,hi,locate_none fresh.1]
      simp [md]
    have added : F i=md x z := by simp [F,weight_eq,hi,locate]
    have bal := Belt.transfer F G _ (Geo.clean_labels n) i (Geo.complete_labels n i) same
    rw [removed,added] at bal
    change Geo.score n (board n ((x,z)::s))+0=Geo.score n (board n s)+md x z at bal
    rw [prev] at bal
    rw [amount]; omega

theorem BoardOK.score (h : BoardOK n s) : Geo.score n (board n s)=amount s := by
  apply score_stock h.targetFresh
  intro z hit
  exact home_full (h.destination hit).1 (h.destination hit).2

end MDJoin
#print axioms MDJoin.BoardOK.solid
#print axioms MDJoin.BoardOK.short
#print axioms MDJoin.BoardOK.score
