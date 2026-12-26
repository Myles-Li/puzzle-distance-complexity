/-
SPDX-License-Identifier: MIT
对各行计一次必要绕行，每次滑步至多解除一行，并需要把就位块挪开。
因此增加两倍计数给出一致、可直接计算的可采纳估价。
-/
import BasinGate
open ClearRows Parking OptimalSearch Belt.Reversed
namespace Geo.Basin
set_option maxHeartbeats 1150000
variable {n k b : Nat} {x y : Normal n} {r : Int}

def across (n : Nat) (x : Normal n) : Nat → Nat
  | 0 => 0
  | k+1 => across n x k + if gate n x ((k:Int)+2) then 1 else 0

def bonus (n : Nat) (x : Normal n) := score n x + 2*across n x (n-2)

theorem across_mono (p : ∀ r : Int, 2≤r → r≤(k:Int)+1 → gate n x r → gate n y r) :
    across n x k≤across n y k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have a := ih (fun r lo hi => p r lo (by omega))
    have h := p ((k:Int)+2) (by omega) (by omega)
    simp only [across]
    by_cases seen : gate n x ((k:Int)+2)
    · rw [if_pos seen,if_pos (h seen)]
      omega
    rw [if_neg seen]
    omega

theorem drops_one (p : ∀ j, gate n x j → ¬gate n y j → r=j) (k : Nat) :
    across n x k≤across n y k+1 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    simp only [across]
    split
    · rename_i old
      split
      · omega
      rename_i lost
      have eq := p _ old lost
      have better : across n x k ≤ across n y k := by
        apply across_mono
        intro j _ hi before
        by_cases h : gate n y j
        · exact h
        have := p j before h
        omega
      omega
    split <;> omega

theorem bonus_consistent (e : RealEdge n x y) : bonus n x ≤ bonus n y+1 := by
  unfold bonus
  by_cases all : ∀ r, gate n x r → gate n y r
  · have c := across_mono (k:=n-2) (x:=x) (y:=y) (fun r _ _ => all r)
    have := score_step e
    omega
  obtain ⟨r,bad⟩ := Classical.not_forall.mp all
  have before : gate n x r := by
    by_cases h : gate n x r
    · exact h
    exact False.elim (bad (fun g => False.elim (h g)))
  have lost : ¬gate n y r := fun g => bad (fun _ => g)
  obtain ⟨i,hit⟩ := e.2.2.2.2
  have extra := breaks_tile e hit (gate_loss e hit before lost).1
  have cost := drops_one (x:=x) (y:=y) (r:=((rowGoal n).1 i).1)
    (fun _ a b => (gate_loss e hit a b).2) (n-2)
  omega


theorem zero_gates (n k : Nat) : across n (rowGoal n) k=0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have done : ¬gate n (rowGoal n) ((k:Int)+2) := by
      intro h
      obtain ⟨_,_,_,i,blocked⟩ := gate_iff.mp h
      unfold held at blocked
      omega
    rw [across,ih,if_neg done]

theorem bonus_walk (p : Walk (RealEdge n) x k y) : bonus n x≤k+bonus n y := by
  induction p with
  | root => simp
  | snoc _ e ih => have := bonus_consistent e; omega

theorem bonus_low (p : Walk (RealEdge n) x k (rowGoal n)) : bonus n x≤k := by
  have h := bonus_walk p
  have endp : bonus n (rowGoal n)=0 := by rw [bonus,zero_score,zero_gates,Nat.mul_zero]
  rwa [endp,Nat.add_zero] at h

theorem admissible_bonus (n : Nat) : Admissible (RealEdge n) (bonus n) 1 (rowGoal n) := by
  intro v k p
  rw [Nat.one_mul]
  exact bonus_low p

theorem bonus_gain (n : Nat) (x : Normal n) : score n x≤bonus n x := Nat.le_add_right _ _

theorem counted (holds : ∀ j : Int, 2≤j → j≤(k:Int)+1 → gate n x j)
    (enough : k≤b) : k≤across n x b := by
  induction b generalizing k with
  | zero => omega
  | succ b ih =>
    rw [across]
    by_cases high : k≤b
    · have := ih holds high
      omega
    rw [if_pos (holds _ (by omega) (by omega))]
    exact Nat.le_trans enough (Nat.succ_le_succ (ih
      (fun j lo hi => holds _ lo (by omega)) (Nat.le_refl b)))

#print axioms bonus_consistent
#print axioms admissible_bonus
end Geo.Basin
