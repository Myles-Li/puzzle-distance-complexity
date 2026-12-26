-- SPDX-License-Identifier: MIT
import EditFour

/-! 滑块拼图的实际交换图和两个指定低费端点。 -/
namespace Grid.Duo.Middle.Edition
open Physical PuzzleLogic SwitchCost
variable {q d : Nat}

variable {r : Nat}
def slideGraph (f : Statement q (Fin r)) (hd : 1≤d) : Graph (Board (offer f hd).n) :=
  let o := offer f hd
  ⟨fun A => o.fill A ∧ Within o.rule A o.K,
   fun A C t => Number (fun i => A i≠C i) t⟩

theorem slide_test (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (u : Code q d) :
    (slideGraph f hd).ok (plate f hd u) ↔ (Matched hd u → ∃ y, Holds f (read hd u) y) := by
  constructor
  · intro h m
    apply Classical.byContradiction
    intro bad
    have high := (price f hq hd u).2.mpr ⟨m,bad⟩
    have impossible := high.threshold.mp h.2
    omega
  intro pass
  exact ⟨(output f hd).2.2.ok _,((price f hq hd u).1.mpr (fun bad => bad.2 (pass bad.1))).1⟩

def slideChart (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) :
    Chart (slideGraph f hd) q hd where
  shows u A := plate f hd u=A
  exists_at u := ⟨_,rfl⟩
  covers A a := (output f hd).2.2.onto A a.1
  metric := by
    intro u v A C a c t
    subst A
    subst C
    exact ⟨fun h => Number.unique h (printed f hd _ _),fun e => e.symm ▸ printed f hd _ _⟩
  free := by
    intro u A a out
    subst A
    exact (slide_test f hq hd u).mpr (fun m => (out m).elim)

open Four (startWord endWord SAT lift leftBoard rightBoard)
open Small (once)

theorem slide_gap (g : Form (Fin r)) :
    let G := slideGraph (Four.lift g) once
    let A := leftBoard g
    let C := rightBoard g
    G.ok A ∧ G.ok C ∧ G.differs A C 6 ∧
    (ShortPair G A C ↔ SAT g) ∧ (Shortest G A C 2 ↔ SAT g) ∧ (Shortest G A C 4 ↔ ¬SAT g) := by
  refine local_gap (slideChart (Four.lift g) (by decide) once) (SAT g) ?_ rfl rfl
  intro u D s m
  change plate (Four.lift g) once u=D at s
  subst D
  rw [slide_test _ (by decide)]
  exact ⟨fun t => (Exists.imp (fun y => (Four.source g _ y).mp) (t m)),
    fun ok _ => Exists.imp (fun y => (Four.source g _ y).mpr) ok⟩

#print axioms slide_test
#print axioms slideChart
#print axioms slide_gap

end Grid.Duo.Middle.Edition
