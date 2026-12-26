/-
SPDX-License-Identifier: MIT
比较两种求解策略的实际全程展开数。两种算法均以固定曼哈顿和为唯一估价，
均不要求最短解。只给定标记极小盘，无须提供共同起点或任何下降路线。
-/
import EscapeGap
import EscapeTotal
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Exit
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

theorem phase_margin {L : Nat} (big : 512≤n) (lower : 2^L≤n) (large : 8388608≤L) :
    2^(L*n/32)*2^(135196*n)≤(n/16)^(n/16) := by
  have lo : 2^(L-4)≤n/16 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    rw [show 16=2^4 by decide,←Nat.pow_add,Nat.sub_add_cancel (by omega)]
    exact lower
  have room := Nat.mul_le_mul_left (L-4) (show n≤17*(n/16) by omega)
  rw [Nat.mul_left_comm] at room
  have bonus := Nat.mul_le_mul_right n large
  have e : L*n/32+135196*n≤(L-4)*(n/16) := by
    have shift : L*n=(L-4)*n+4*n := by
      rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    omega
  rw [←Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) e)
    (by rw [Nat.pow_mul];exact Nat.pow_le_pow_left lo _)

def SeparatedCosts (n R h N : Nat) :=
  ∃ s : Normal n, Arrive n (rowGoal n) s ∧ Stuck n R s ∧
    ∃ Y : Fin N → Normal n, (∀ i j, Y i=Y j → i=j) ∧
    (∀ i, Trap n R h s (Y i) ∧
      (∃ k, First n (Y i) k ∧ 2*R+1≤k ∧ k≤5984*n) ∧
      (∀ early, EHC.Cost early (Y i) (2^(n-1))) ∧
      Front.EveryOrder (Y i) R ((n/16)^(n/16)) ∧
      Breadth.Cost (Y i) (2^(n-1)) (4^(5984*n)) ∧
      Improve.Cost (Y i) ((n/16)^(n/16))) ∧
    ∀ i j, i≠j → Separated n R (Y i) (Y j)

theorem solve_gap (big : 512≤n) :
    let q := n/256
    let R := barrier n
    let N := multiplicity q
    2^(inputBits n)≤N^6193152 ∧ 15*n≤16*R ∧ SeparatedCosts n R (depth q) N := by
  obtain ⟨exp,deep,start,good,stuck,Y,inj,localFacts,split⟩ := districts big
  refine ⟨exp,deep,start,good,stuck,Y,inj,?_,fun _ _ ne => (split _ _ ne).1⟩
  intro i
  obtain ⟨a,many,_,every,_⟩ := localFacts i
  have pos : 0<score n (Y i) := by
    have two : 2≤n/256 := by omega
    have := depth_long two
    have value := a.value
    omega
  exact ⟨a,worst (by omega) a,EHC.hard (by omega) (by omega) a,every,
    Breadth.hard (by omega) (by omega) a,Improve.hard a pos many⟩

theorem solve_ratio {L R : Nat} {early : Bool} {D : List (Normal n)}
    (big : 512≤n) (lower : 2^L≤n) (large : 8388608≤L)
    (b : EHC.Cost early x (2^(n-1))) (g : Front.EveryOrder x R ((n/16)^(n/16)))
    (ehc : EHC.Climb early x (rowGoal n) k l r) (gbfs : Front.Run x [] D) (done : Front.Done x D) :
    2^(L*n/32)*l<D.length := by
  obtain ⟨E,z,_,_,_,post,_,_,amount,_⟩ := g.2 D gbfs done
  have monotone {C D : List (Normal n)} (p : Front.Run x C D) : C.length≤D.length := by
    induction p with
    | stay => exact Nat.le_refl _
    | push _ _ _ ih => rw [List.length_cons];omega
  have le := monotone post
  rw [List.length_cons] at le
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left _ (b.2.1 _ _ _ _ ehc))
    (phase_margin big lower large)) (by omega)

#print axioms solve_gap
#print axioms solve_ratio
end Geo.Basin.Exit
