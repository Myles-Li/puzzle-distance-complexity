/-
SPDX-License-Identifier: MIT
共同起点的每个标记极小盘，在相同的首次生成降分盘规则下，
分层广度优先有单指数的精确阶，按曼哈顿和贪心至少达到 2^Ω(n log n)。
二者的队列规则各自允许全部平局次序。只计算展开的不同盘。
-/
import EscapeBreadth
import EscapeGreedy
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Exit
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

theorem margin {L : Nat} (big : 512≤n) (lower : 2^L≤n) (large : 524288≤L) :
    2^(L*n/32)*4^(5984*n)≤(n/16)^(n/16) := by
  have lo : 2^(L-4)≤n/16 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    rw [show 16=2^4 by decide,←Nat.pow_add,Nat.sub_add_cancel (by omega)]
    exact lower
  have room := Nat.mul_le_mul_left (L-4) (show n≤17*(n/16) by omega)
  rw [Nat.mul_left_comm] at room
  have bonus := Nat.mul_le_mul_right n large
  have e : L*n/32+2*(5984*n)≤(L-4)*(n/16) := by
    have shift : L*n=(L-4)*n+4*n := by
      rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    omega
  calc
    2^(L*n/32)*4^(5984*n) = 2^(L*n/32+2*(5984*n)) := by
      rw [Nat.pow_add,Nat.pow_mul 2 2 (5984*n)]
    _ ≤ 2^((L-4)*(n/16)) := Nat.pow_le_pow_right (by decide) e
    _ = (2^(L-4))^(n/16) := Nat.pow_mul ..
    _ ≤ (n/16)^(n/16) := Nat.pow_le_pow_left lo _

def Gap (n R h N : Nat) :=
  ∃ s : Normal n, Arrive n (rowGoal n) s ∧ Stuck n R s ∧
    ∃ Y : Fin N → Normal n, (∀ i j, Y i=Y j → i=j) ∧
    (∀ i, Trap n R h s (Y i) ∧
      (∃ k, First n (Y i) k ∧ 2*R+1≤k ∧ k≤5984*n) ∧
      Breadth.Cost (Y i) (2^(n-1)) (4^(5984*n)) ∧
      Improve.Cost (Y i) ((n/16)^(n/16))) ∧
    ∀ i j, i≠j → Separated n R (Y i) (Y j)

theorem gap (big : 512≤n) :
    let q := n/256
    let R := barrier n
    let N := multiplicity q
    2^(inputBits n)≤N^6193152 ∧ 15*n≤16*R ∧ Gap n R (depth q) N := by
  obtain ⟨exp,deep,start,good,stuck,Y,inj,localFacts,split⟩ := districts big
  refine ⟨exp,deep,start,good,stuck,Y,inj,?_,fun _ _ ne => (split _ _ ne).1⟩
  intro i
  obtain ⟨a,many,_⟩ := localFacts i
  have pos : 0<score n (Y i) := by
    have two : 2≤n/256 := by omega
    have := depth_long two
    have value := a.value
    omega
  exact ⟨a,worst (by omega) a,Breadth.hard (by omega) (by omega) a,Improve.hard a pos many⟩

theorem ratio {L : Nat} {C : Breadth.Log n} {D : List (Normal n)}
    (big : 512≤n) (lower : 2^L≤n) (large : 524288≤L)
    (b : Breadth.Cost x (2^(n-1)) (4^(5984*n))) (g : Improve.Cost x ((n/16)^(n/16)))
    (bfs : Breadth.Run x [] C) (gbfs : Improve.Run x [] D) (done : Improve.Done x D) :
    2^(L*n/32)*C.length<D.length :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left _ (b.2.1 _ bfs))
    (margin big lower large)) (g.2 D gbfs done).2

#print axioms gap
#print axioms ratio
end Geo.Basin.Exit
