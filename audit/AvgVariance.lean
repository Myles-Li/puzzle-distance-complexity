-- SPDX-License-Identifier: MIT
-- 二阶中心矩去分母后的完整不等式。统计量估计误差单位是 n²，方差单位是 n⁴。
import AvgLayers
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n M K : Nat} {B : Nat → Board} {F : Board → Nat}

def flag (u i v : Nat) := if u*(i+1)≤v then 1 else 0
def level (u k v : Nat) := 1+total k (fun i => (2*i+3)*flag u i v)

theorem level_sum (n M u k : Nat) (B : Nat → Board) (X : Board → Nat) :
    weighted n M B (fun A => level u k (X A)) =
    readers n M B + total k (fun i => (2*i+3)*weighted n M B (fun A => flag u i (X A))) := by
  unfold weighted level readers
  simp only [Nat.mul_add (accept _ _),Nat.mul_one,total_add]
  apply congrArg (_+·)
  apply Eq.symm
  conv => lhs; arg 2; ext i; rw [←total_mul]
  rw [transpose k M (fun i a => (2*i+3)*(accept n (B a)*flag u i (X (B a))))]
  apply total_change
  intro j _
  rw [←total_mul]
  apply total_change
  intro i _
  exact Nat.mul_left_comm _ _ _

noncomputable def drift (n M : Nat) (B : Nat → Board) (F : Board → Nat) (A : Board) :=
  distZ (weighted n M B F) (readers n M B*F A)

theorem flag_eq (n M : Nat) (B : Nat → Board) (F : Board → Nat) (i : Nat) :
    weighted n M B (fun A => flag (readers n M B*width n 1) i (drift n M B F A)) =
      deviation n M B F (width n (i+1)) := by
  unfold deviation weighted
  apply total_change
  intro j _
  have eq : width n 1*(i+1)=width n (i+1) := by simp [width]
  simp only [flag,drift,Nat.mul_assoc (readers n M B),eq,dist_ge,weighted]

noncomputable def varianceBill (n M : Nat) (B : Nat → Board) (F : Board → Nat) :=
  weighted n M B (fun A => (drift n M B F A)^2)

theorem variance (hn : 5≤n) (r : Roster (Regular n) M B) (h : stable n F) :
    varianceBill n M B F ≤ (readers n M B*width n 1)^2*(41*readers n M B) := by
  let W := readers n M B
  let U := W*width n 1
  let X := drift n M B F
  let k := tallyB M B X
  have wp : 0<W := by
    obtain ⟨_,a,_⟩ := good_exists hn 0
    obtain ⟨_,hi,_⟩ := r.covers _ a
    have eq : 2*W=M := half_all hn r
    omega
  have pos : 0<U := Nat.mul_pos wp (by
    unfold width;exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (by decide))
  have bound : varianceBill n M B F ≤ U^2*weighted n M B (fun A => level U k (X A)) := by
    unfold varianceBill weighted
    rw [←total_mul]
    apply total_mono
    intro j hj
    have le : X (B j)≤U*(k+1) :=
      Nat.le_trans (max_bound r X (r.ok j hj)) (Nat.le_trans (Nat.le_succ k)
        (Nat.le_mul_of_pos_left _ pos))
    rw [Nat.mul_left_comm (U^2)]
    exact Nat.mul_le_mul_left _ (layer_cost _ _ _ le)
  refine Nat.le_trans bound (Nat.mul_le_mul_left _ ?_)
  rw [level_sum]
  have dev (i : Nat) : 2^((i+1)^2)*weighted n M B (fun A => flag U i (X A))≤8*W := by
    dsimp only [U,W,X]
    rw [flag_eq]
    exact subgaussian hn r h (i+1) (Nat.zero_lt_succ _)
  have le := weighted_stages (fun i => weighted n M B (fun A => flag U i (X A))) dev k
  change W+_≤41*W
  exact Nat.le_trans (Nat.add_le_add_left le _) (by omega)

end BoardSpread
#print axioms BoardSpread.variance
