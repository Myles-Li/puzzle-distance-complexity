-- SPDX-License-Identifier: MIT
-- 在门槛间截断函数。两侧权值的乘积恒定，因而不需要预设函数全局上界。
import AvgMoment
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n z T d a b : Nat} {f : Board → Nat}

def lip (n : Nat) (f : Board → Nat) := ∀ A B, Regular n A → Regular n B → near A B →
    f A≤f B+1

def clip (T d x : Nat) := min d (x-T)
def up (z d a : Nat) := (z+1)^a*z^(d-a)
def hiW (z T d : Nat) (f : Board → Nat) (A : Board) := up z d (clip T d (f A))
def loW (z T d : Nat) (f : Board → Nat) (A : Board) := up z d (d-clip T d (f A))

theorem clip_small (T d x : Nat) : clip T d x≤d := Nat.min_le_left _ _
theorem clip_le (T d : Nat) (h : a≤b+1) : clip T d a ≤ clip T d b+1 := by
  unfold clip
  omega

theorem up_one (h : a<d) : z*up z d (a+1)=(z+1)*up z d a := by
  unfold up
  have e : z^(d-a)=z^(d-(a+1))*z := by
    rw [←Nat.pow_succ,show (d-(a+1)).succ=d-a by omega]
  rw [e,Nat.pow_succ]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem up_mono (h : a≤b) (p : b≤d) : up z d a ≤ up z d b := by
  induction b with
  | zero => rw [show a=0 by omega];exact Nat.le_refl _
  | succ b ih =>
    by_cases eq : a=b+1
    · rw [eq];exact Nat.le_refl _
    refine Nat.le_trans (ih (by omega) (by omega)) ?_
    apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ z)
    rw [←up_one (by omega)]
    exact Nat.mul_le_mul_right _ (Nat.le_succ z)

theorem up_slow (h : a≤b+1) (p : a≤d) (q : b≤d) :
    z*up z d a≤(z+1)*up z d b := by
  by_cases eq : a=b+1
  · rw [eq,up_one (by omega)];exact Nat.le_refl _
  exact Nat.mul_le_mul (Nat.le_succ _) (up_mono (by omega) q)

theorem hi_slow (l : lip n f) : slow n z (hiW z T d f) :=
  fun _ _ a b h => up_slow (clip_le _ _ (l _ _ a b h)) (clip_small _ _ _) (clip_small _ _ _)

theorem lo_slow (l : lip n f) : slow n z (loW z T d f) := by
  intro A B a b e
  have eq := clip_le T d (l _ _ b a e.symm)
  exact up_slow (by omega) (Nat.sub_le _ _) (Nat.sub_le _ _)

theorem diagonal (z T d : Nat) (f : Board → Nat) (A : Board) :
    hiW z T d f A*loW z T d f A≤(z+1)^d*z^d := by
  unfold hiW loW up
  have eq := clip_small T d (f A)
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add,←Nat.pow_add]
  rw [show clip T d (f A)+(d-clip T d (f A))=d by omega,
    show d-clip T d (f A)+(d-(d-clip T d (f A)))=d by omega]
  exact Nat.le_refl _

theorem hi_full (z : Nat) (h : T+d≤a) : up z d (clip T d a)=(z+1)^d := by
  rw [show clip T d a=d by unfold clip;omega]
  simp [up]

theorem lo_full (z d : Nat) (h : a≤T) : up z d (d-clip T d a)=(z+1)^d := by
  rw [show clip T d a=0 by unfold clip;omega]
  simp [up]

end BoardSpread
#print axioms BoardSpread.hi_slow
#print axioms BoardSpread.lo_slow
#print axioms BoardSpread.diagonal
