-- SPDX-License-Identifier: MIT
import EditDistance

/-! 四位的局部间隙。两张指定便宜盘各有廉价证书，其共同邻点皆为中心码。 -/
namespace Grid.Duo.Middle.Edition
open Physical PuzzleLogic SwitchCost
variable {B : Type} {G : Graph B} {A C : B}

open Four (startWord endWord start_low end_low gap test_middle)
open Small (once)

theorem local_gap (T : Chart G 2 once) (Z : Prop)
    (at_code : ∀ {w D}, T.shows w D → Matched once w → (G.ok D ↔ Z))
    (a : T.shows startWord A) (c : T.shows endWord C) :
    G.ok A ∧ G.ok C ∧ G.differs A C 6 ∧
    (ShortPair G A C ↔ Z) ∧ (Shortest G A C 2 ↔ Z) ∧ (Shortest G A C 4 ↔ ¬Z) := by
  have la := T.free a start_low
  have lc := T.free c end_low
  have iff2 : Walk G A C 2 ↔ Z := by
    constructor
    · intro p
      obtain ⟨_,_,j,k,b,l⟩ := has_middle T a c gap p
      exact (at_code b (test_middle _ j k)).mp l
    intro ok
    let t := flipBit ⟨0,by decide⟩ startWord
    have e : distance startWord t=1 := flip_cost _ _
    have f : distance t endWord=1 := by
      change distance (flipBit ⟨0,by decide⟩ startWord) endWord=1
      decide
    obtain ⟨_,b⟩ := T.exists_at t
    exact via T a c la lc e f b ((at_code b (test_middle _ e f)).mpr ok)
  have len : Shortest G A C 2 ↔ Z := by
    refine ⟨fun h => iff2.mp h.1,fun ok => ⟨iff2.mpr ok,?_⟩⟩
    intro k p
    have lo := (bounds T p a c).1
    rwa [gap] at lo
  refine ⟨la,lc,(T.metric a c _).mpr (by rw [gap]),(near_two T a c gap).trans iff2,len,?_,?_⟩
  · intro big ok
    have h := big.2 _ (iff2.mpr ok)
    omega
  intro fail
  rcases distance_rule T a c la lc (by decide) with h|h
  · rw [gap] at h
    exact (fail (len.mp h)).elim
  exact h.2.2.2

#print axioms local_gap

end Grid.Duo.Middle.Edition
