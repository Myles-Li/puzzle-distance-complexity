-- SPDX-License-Identifier: MIT
-- 任意两个相隔足够远的盘面集合不能同时很大。以整数给出任意均匀无重复枚举的结论。
import AvgWeights
import AvgPowers
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n M z k t d T : Nat} {B : Nat → Board} {f L R : Board → Nat}

def tallyB (M : Nat) (B : Nat → Board) (I : Board → Nat) :=
  total M (fun j => I (B j))

theorem tally_le {I w : Board → Nat} {u : Nat} (r : Roster (Regular n) M B)
    (ok : ∀ A, Regular n A → I A=0 ∨ (I A=1 ∧ w A=u)) :
    u*tallyB M B I ≤ total M (fun j => w (B j)) := by
  rw [tallyB,←total_mul]
  apply total_mono
  intro j hj
  rcases ok _ (r.ok j hj) with h|⟨h,eq⟩
  · rw [h,Nat.mul_zero];exact Nat.zero_le _
  rw [h,Nat.mul_one,eq]
  exact Nat.le_refl _

theorem two_classes (r : Roster (Regular n) M B) (h : lip n f)
    (left : ∀ A, Regular n A → L A=0 ∨ (L A=1 ∧ f A≤T))
    (right : ∀ A, Regular n A → R A=0 ∨ (R A=1 ∧ T+d≤f A)) (z : Nat) :
    (z^2)^(n*n)*((z+1)^d*(tallyB M B R*tallyB M B L)) ≤
      (z^2+1)^(n*n)*(M*(M*z^d)) := by
  have X : (z+1)^d*tallyB M B R ≤ total M (fun j => hiW z T d f (B j)) := by
    apply tally_le r
    intro A a
    rcases right _ a with zero|⟨one,high⟩
    · exact .inl zero
    exact .inr ⟨one,hi_full _ high⟩
  have Y : (z+1)^d*tallyB M B L ≤ total M (fun j => loW z T d f (B j)) := by
    apply tally_le r
    intro A a
    rcases left _ a with zero|⟨one,low⟩
    · exact .inl zero
    exact .inr ⟨one,lo_full _ _ low⟩
  have bill := moment r (hi_slow h) (lo_slow h) (fun A _ => diagonal z T d f A)
  have paid := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul X Y)) bill
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.zero_lt_succ z) (n:=d))
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using paid

theorem separation (r : Roster (Regular n) M B) (h : lip n f)
    (left : ∀ A, Regular n A → L A=0 ∨ (L A=1 ∧ f A≤T))
    (right : ∀ A, Regular n A → R A=0 ∨ (R A=1 ∧ T+z*(2*t+k)≤f A))
    (p : 0<z) (room : n*n≤t*z^2) :
    2^k*(tallyB M B R*tallyB M B L) ≤ M*M := by
  let d := z*(2*t+k)
  let a := (z^2)^(n*n)
  let x := tallyB M B R*tallyB M B L
  have bill := two_classes r h left right z
  have hi := scales (Nat.pow_pos p) room
  have lo := scales_low p (2*t+k)
  rw [Nat.pow_add] at lo
  have u : a*((2^(2*t)*2^k*z^d)*x) ≤ (2^(2*t)*a)*(M*(M*z^d)) :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right x lo))
      (Nat.le_trans bill (Nat.mul_le_mul_right _ hi))
  have pos : 0<2^(2*t)*a*z^d := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega))
    (Nat.pow_pos (Nat.pow_pos p))) (Nat.pow_pos p)
  apply Nat.le_of_mul_le_mul_left _ pos
  simpa only [a,d,x,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using u

theorem tail_bound {c : Nat} (r : Roster (Regular n) M B) (h : lip n f)
    (left : ∀ A, Regular n A → L A=0 ∨ (L A=1 ∧ f A≤T))
    (right : ∀ A, Regular n A → R A=0 ∨ (R A=1 ∧ T+z*(2*t+k)≤f A))
    (p : 0<z) (room : n*n≤t*z^2) (size : M≤c*tallyB M B L) :
    2^k*tallyB M B R ≤ c*M := by
  by_cases zero : M=0
  · subst M;simp [tallyB,total]
  apply remove_right _ (show 0<M by omega)
  refine Nat.le_trans (Nat.mul_le_mul_left _ size) ?_
  have h0 := Nat.mul_le_mul_left c (separation r h left right p room)
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h0

end BoardSpread
#print axioms BoardSpread.separation
#print axioms BoardSpread.tail_bound
