-- SPDX-License-Identifier: MIT
import MDVBISCount
import MDGridAreaBoard
/-! 对任何实际门网，打印端口数与标签拼接费用直接由初始曼哈顿和控制。 -/
namespace MDCalls.Script
open MDJoin MDVisit MDGrid
set_option maxHeartbeats 2200000
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)
   {ρ : T → Bool} {xs : List (MDFlow.Port T C)}

theorem request_bound : requests N + 1 ≤ amount (printing N) := by
  rw [requests,printing_amount]
  omega

theorem printing_time (v : MDFlow.Valid N ρ xs) :
    let M := amount (printing N)
    ticks N ρ xs ≤ (2*M+5)*M+M+3 := by
  obtain ⟨_,len,_,runtime⟩ := send_ok N v
  have small : requests N ≤ amount (printing N) := Nat.le_of_succ_le (request_bound N)
  have prod : (2*requests N+5)*requests N ≤ (2*amount (printing N)+5)*amount (printing N) :=
    Nat.mul_le_mul (by omega) small
  dsimp only
  unfold Tape.cost at runtime
  rw [len] at runtime
  split at runtime <;> omega

end MDCalls.Script

namespace MDCalls.BIS
open MDVisit MDJoin MDGrid Parking Belt.Reversed OptimalSearch MDFlow.Bip
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2000
variable {L R E : Type} [DecidableEq L] [DecidableEq R] [DecidableEq E]
  (G : Graph L R E)

theorem area : 25*length G ≤ side G*side G ∧ side G*side G ≤ 68*length G := by
  rw [←score G]
  exact MDGrid.area_ratio (net G)

theorem summary :
    let n := side G
    let X := start G
    let M := Geo.score n X
    n=136*(G.left.seq.length+G.right.seq.length+1+G.edges.seq.length)+123 ∧
    Belt.Solid n X ∧ X.2=(↑n,↑n) ∧
    (∀ i, Geo.weight (rowGoal n) X i≤2) ∧
    25*M ≤ n*n ∧ n*n ≤ 68*M ∧
    Exact (RealEdge n) X (rowGoal n) M ∧
    Shortest G (directions G empty) ∧
    Card (Shortest G) (number G) ∧ Arrow.Manhattan n X = number G := by
  dsimp only
  rw [score]
  exact ⟨fit G,(printed (net G)).solid,rfl,small G,(area G).1,(area G).2,
    optimum G,known G,card G,counted G⟩

#print axioms MDCalls.Script.printing_time
#print axioms summary
end MDCalls.BIS
