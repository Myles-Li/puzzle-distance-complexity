-- SPDX-License-Identifier: MIT
-- 任意公式簇可嵌入包含 t 个转子的蛇形环，总超额恰为 2(t+不可满足式个数)。
import SnakeBills
import SnakeCompile
import StairBackup
import StairDP
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
open OptimalSearch.Sliding.Hard (Filled)
set_option maxHeartbeats 1900000
set_option maxRecDepth 4000
namespace MDStair.Snake

theorem gap {n N t k : Nat} (pos : 0<n) (big : 64≤N) (small : 4*n≤N) (room : 256*t≤N*N)
    (extra : 4*k+8≤n) : Spaced k (make n N t pos big small room) := by
  intro i z hit near
  have s : Space n N t := ⟨⟨pos,big,small⟩,room⟩
  have hi := (s.decode i.isLt).range big
  change Old 3 (post (row (i.val/cols N)) (i.val%cols N)) z at hit
  change Near k n (main n N) z at near
  obtain ⟨p,p0,d⟩ := near
  have x := (lower p0).1
  have y := (lower hit).2.1
  unfold main at x
  unfold post at y
  unfold low rows at hi
  unfold Geo.md at d
  omega

end MDStair.Snake
namespace MDFlow.Input.Batch
variable {k : Nat} (B : Batch k)

theorem space : 4*k+8≤B.side := by
  unfold side span
  have z : 4*k+8≤B.step := by unfold step; omega
  have j : 1*B.step≤(k+1)*B.step := Nat.mul_le_mul_right B.step (Nat.succ_pos k)
  rw [Nat.one_mul] at j
  exact Nat.le_trans z (Nat.le_trans j (Nat.le_succ _))

structure Expansion {k : Nat} (B : Batch k) where
  N : Nat
  t : Nat
  big : 64≤N
  small : 4*B.side≤N
  room : 256*t≤N*N

namespace Expansion
variable {B : Batch k} (E : Expansion B)

def ring := Snake.make B.side E.N E.t (by have := B.space; omega) E.big E.small E.room
def board := Snake.output E.ring B.board
def word := Snake.emit E.ring B.supplied
def sum := Geo.score E.N E.board
def optimal (q : Nat) := Exact (RealEdge E.N) E.board (rowGoal E.N) q

theorem legal : Legal (Snake.group B.board E.t) :=
  Snake.legal B.result.full B.result.blank B.result.short

theorem solved : E.optimal (E.sum+2*(E.t+B.errors)) :=
  @Snake.stacked B.side E.t E.N k E.ring B.size
    (MDStair.make B.size B.step B.pos B.pos_size B.far) B.group (fun i => lost (B.forms i))
    B.legal E.legal (Snake.gap _ E.big E.small E.room B.space) B.stops B.solves

theorem word_ok :
    Track E.board E.word (rowGoal E.N) ∧ E.word.length=E.sum+(2*k+2*E.t) :=
  @Snake.insert_any B.side E.N E.t E.ring B.board B.supplied (2*k)
    E.legal B.supplied_ok.1 B.supplied_ok.2

theorem properties :
    Filled E.N E.board ∧ E.board.2=corner E.N ∧
    (∀ i, Geo.weight (rowGoal E.N) E.board i≤2) ∧
    E.sum=E.ring.cells.length+1+(B.M+4*E.t) := by
  obtain ⟨p,q⟩ := Ring.printed E.ring.bare E.legal (Belt.index_fresh _)
  refine ⟨p.full,p.blank,p.short,?_⟩
  change E.sum=E.ring.cells.length+1+mass (Snake.group B.board E.t) at q
  rw [Snake.sum] at q
  exact q

theorem exact_iff (h : Nat) : E.optimal (E.sum+2*(E.t+h)) ↔ B.errors=h := by
  constructor
  · intro p
    have e : E.sum+2*(E.t+h)=E.sum+2*(E.t+B.errors) :=
      Nat.le_antisymm (p.2 _ E.solved.1) (E.solved.2 _ p.1)
    omega
  intro e
  rw [←e]
  exact E.solved

#print axioms solved
#print axioms word_ok
#print axioms exact_iff
end Expansion
end MDFlow.Input.Batch
