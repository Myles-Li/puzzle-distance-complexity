-- SPDX-License-Identifier: MIT
-- 以合法盘的精确均值为中心，合并两侧偏差。取补上界用实际有限枚举计算，无须先知道直径。
import AvgAbove
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n M z k t : Nat} {A : Board} {B : Nat → Board} {F : Board → Nat}

def flip (Q : Nat) (F : Board → Nat) := fun A => Q - F A

theorem flip_stable (h : stable n F) (Q : Nat) : stable n (flip Q F) := by
  intro A C a w c v L d
  have e := h _ _ c v a w _ (fun _ q => d _ (Ne.symm q))
  have nn := Nat.zero_le (unit n*((L.length+1)/2))
  unfold flip;omega

theorem below_total {f : Nat → Nat} {i : Nat} (h : i<M) : f i≤total M f := by
  induction M with
  | zero => omega
  | succ M ih =>
    rw [total]
    by_cases eq : i=M
    · subst i;exact Nat.le_add_left _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem max_bound (r : Roster (Regular n) M B) (F : Board → Nat) (a : Regular n A) :
    F A≤tallyB M B F := by
  obtain ⟨j,hj,rfl⟩ := r.covers _ a
  exact below_total (f:=fun i => F (B i)) hj

theorem flip_mean (r : Roster (Regular n) M B) (F : Board → Nat) :
    weighted n M B (flip (tallyB M B F) F)+weighted n M B F =
      readers n M B*tallyB M B F := by
  unfold weighted readers
  rw [←total_add,Nat.mul_comm,←total_mul]
  apply total_change
  intro i hi
  rw [←Nat.mul_add,flip,Nat.sub_add_cancel (max_bound r F (r.ok i hi)),Nat.mul_comm]

noncomputable def deviation (n M : Nat) (B : Nat → Board) (F : Board → Nat) (q : Nat) :=
  weighted n M B (fun A =>
    if weighted n M B F + readers n M B*q ≤ readers n M B*F A ∨
      readers n M B*F A + readers n M B*q ≤ weighted n M B F then 1 else 0)

theorem tails (r : Roster (Regular n) M B) (F : Board → Nat) (q : Nat) :
    deviation n M B F q ≤ upper n M B F q + upper n M B (flip (tallyB M B F) F) q := by
  unfold deviation upper
  let Q := tallyB M B F
  let X := flip Q F
  have e : weighted n M B X+weighted n M B F=readers n M B*Q := flip_mean r F
  unfold weighted
  rw [←total_add]
  apply total_mono
  intro i hi
  have a : X (B i)+F (B i)=Q := Nat.sub_add_cancel (max_bound r F (r.ok i hi))
  have b := congrArg (fun t => readers n M B*t) a
  dsimp only at b
  rw [Nat.mul_add] at b
  rw [←Nat.mul_add]
  apply Nat.mul_le_mul_left
  change (if weighted n M B F + readers n M B*q ≤ readers n M B*F (B i) ∨
    readers n M B*F (B i) + readers n M B*q ≤ weighted n M B F then 1 else 0) ≤
    (if weighted n M B F + readers n M B*q ≤ readers n M B*F (B i) then 1 else 0) +
    (if weighted n M B X + readers n M B*q ≤ readers n M B*X (B i) then 1 else 0)
  split <;> split <;> split <;> omega

theorem two_sides (hn : 5≤n) (r : Roster (Regular n) M B) (h : stable n F)
    (p : 0<z) (room : n*n≤t*z^2) (k : Nat) :
    2^k*deviation n M B F (unit n*(z*(2*t+k)+1)) ≤ 8*readers n M B := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ (tails r F _)) ?_
  rw [Nat.mul_add]
  have a := one_side hn r h p room k
  have b := one_side hn r (flip_stable h (tallyB M B F)) p room k
  omega
end BoardSpread
#print axioms BoardSpread.two_sides
