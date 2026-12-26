-- SPDX-License-Identifier: MIT
-- 在共同起点上，精确估价和未打折曼哈顿和均使根键等于最优长度。
import GeoTie
import TieStop
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo
open OptimalSearch.AStar.Tie
variable {n N q scale : Nat} {S u : Normal n}

def Stops (n scale : Nat) (S : Normal n) (H : Normal n → Nat) : Prop :=
  let D := score n S
  ∀ prune fuel,
    AStar.check (adjacent n) H scale D (rowGoal n) (fuel+1) (AStar.init S)=
      some (true,AStar.init S) ∧
    IDAStar.trial (adjacent n) H scale S (rowGoal n) prune (scale*D-1)=
      .failed (some (scale*D)) [] ∧
    ∃ r, IDAStar.run (adjacent n) H scale S (rowGoal n) prune (fuel+1)=some r ∧
      r.last=none ∧ r.threshold=scale*D ∧ r.goal.x=rowGoal n ∧ r.goal.g=D

theorem Cloud.stopping (many : 0<N) (data : Cloud n N S) (pos : 0<scale)
    (H : Normal n → Nat) (adm : Admissible (RealEdge n) H scale (rowGoal n))
    (sat : H S=scale * score n S) :
    Stops n scale S H := by
  intro prune fuel
  exact ⟨zero_check _ _ _ sat,zero_trial _ _ _ sat (Nat.mul_pos pos (data.positive many)),
    one_trial (standard_edges n) adm pos data.2.1 sat _ _⟩

theorem Cloud.stop_exact (many : 0<N) (data : Cloud n N S) (pos : 0<scale) :
    Stops n scale S (exactScore n scale) :=
  data.stopping many pos _ (admissible_exact _ _ _) (exact_root data.2.1 scale)

theorem Cloud.stop_manhattan (many : 0<N) (data : Cloud n N S) :
    Stops n 1 S (score n) := by
  apply data.stopping many (by decide)
  · intro x k path
    rw [Nat.one_mul]
    exact score_le path
  rw [Nat.one_mul]

theorem cloud_search (two : 2≤q) (fit : 256*q≤n) (net : Network n q) :
    ∃ S, Cloud n (multiplicity q) S ∧
      Stops n 1 S (score n) ∧
      (∃ a u, trial (adjacent n) (score n) 1 (score n S) S (rowGoal n) false=some (a,u) ∧
        u.x=rowGoal n ∧ u.g=score n S ∧
        multiplicity q≤cardinal (a.history.map AStar.Node.x)) ∧
      ∀ L, 0<L → Contrast n (multiplicity q) L S ∧ Stops n L S (exactScore n L) := by
  obtain ⟨S,data⟩ := cloud two fit net
  exact ⟨S,data,data.stop_manhattan (positive q),data.manhattan_shallow,
    fun _ pos => ⟨data.tie (positive q) pos,data.stop_exact (positive q) pos⟩⟩

end Geo
#print axioms Geo.Cloud.stop_exact
#print axioms Geo.Cloud.stop_manhattan
#print axioms Geo.cloud_search
