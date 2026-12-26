-- SPDX-License-Identifier: MIT
import MDVBIS
import MDVCount
/-!
按两种互不调用的有限枚举分别计算二部图独立集数和最短方向串数。
前者枚举顶点集，后者只枚举四方向串并逐牌验证，数值完全相等。
-/
namespace MDCalls.BIS
open MDVisit MDJoin MDGrid Parking Belt.Reversed OptimalSearch MDFlow.Bip
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2000
variable {L R E : Type} [DecidableEq L] [DecidableEq R] [DecidableEq E]
    (G : Graph L R E)

theorem card : Card (Shortest G) (number G) :=
  transfer (independent_card G) (directions G) (chosen G) (bijection G).1 (bijection G).2

theorem priced (k : Nat) : Exact (RealEdge (side G)) (start G) (rowGoal (side G)) k ↔
    k=length G := by
  constructor
  · intro h
    exact Nat.le_antisymm (h.2 _ (optimum G).1) ((optimum G).2 _ h.1)
  rintro rfl
  exact optimum G

theorem counted : Arrow.Manhattan (side G) (start G) = number G := by
  have dense : Belt.Solid (side G) (start G) := (printed (net G)).solid
  have k := Arrow.census_card dense (length G)
  have eq : (fun ds => Arrow.Moves (side G) (start G) ds (rowGoal (side G)) ∧
      ds.length=length G)=Shortest G := by
    funext ds
    apply propext
    rw [Shortest,priced]
  rw [eq] at k
  rw [Arrow.Manhattan,score]
  exact k.unique (card G)

theorem total_small {n : Nat} {X : Normal n} (small : ∀ i, Geo.weight (rowGoal n) X i≤2)
    (l : List (Number n)) : Geo.manhattan l (rowGoal n) X≤2*l.length := by
  induction l with
  | nil => simp [Geo.manhattan,total]
  | cons i l ih =>
    change Geo.weight (rowGoal n) X i + Geo.manhattan l (rowGoal n) X≤_
    rw [List.length_cons]
    have := small i
    omega

theorem word_bound : length G≤2*(side G*side G-1) := by
  have k := total_small (small G) (Geo.labels (side G))
  rw [Geo.labels,Belt.index_size] at k
  rw [←score G]
  exact k

theorem verification (ds : List Arrow.Dir) (cost : ds.length=length G) :
    let r := Arrow.table (side G) (start G) ds (Geo.labels (side G))
    (r.out=true ↔ Shortest G ds) ∧
    r.time≤2*(side G*side G-1)+1+(side G*side G-1)*(2*(side G*side G-1)+2) := by
  let n := side G
  have full : Belt.Solid n (start G) := (printed (net G)).solid
  obtain ⟨eq,time⟩ := Arrow.timed full ds
  dsimp only
  constructor
  · rw [eq,Shortest,priced,cost,and_iff_left rfl]
  rw [time,cost]
  exact Nat.add_le_add (Nat.succ_le_succ (word_bound G))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (word_bound G) 2))

#print axioms card
#print axioms counted
#print axioms word_bound
#print axioms verification

end MDCalls.BIS
