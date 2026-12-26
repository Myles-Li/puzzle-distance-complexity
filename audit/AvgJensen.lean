-- SPDX-License-Identifier: MIT
-- 合法盘上指数权的均值下界。右侧上界仍可直接使用全体置换的双样本矩。
import AvgSlope
import AvgAmplify
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n M z H T : Nat} {A : Board} {f : Board → Nat} {B : Nat → Board}

theorem anchored_cost (h : T≤H) (z n : Nat) (f : Board → Nat) (A : Board) :
    ((z+1+T)*downW z H T)*accept n A ≤
      (z+1)*loW z 0 H f A + downW z H T*(accept n A*f A) := by
  by_cases win : wins n A
  · simp only [accept,if_pos win,Nat.mul_one,Nat.one_mul]
    have p : clip 0 H (f A) ≤ f A := by unfold clip;omega
    have q := tangent z h (clip_small 0 H (f A))
    rw [Nat.mul_comm _ (f A)]
    exact Nat.le_trans q (Nat.add_le_add_left (Nat.mul_le_mul_right _ p) _)
  simp [accept,win,Nat.zero_le]

theorem jensen (h : T≤H) (avg : weighted n M B f ≤ T*readers n M B) (z : Nat) :
    downW z H T*readers n M B≤total M (fun i => loW z 0 H f (B i)) := by
  have c := total_mono M (fun i _ => anchored_cost h z n f (B i))
  rw [total_mul,total_add,total_mul,total_mul] at c
  change (z+1+T)*downW z H T*readers n M B ≤ (z+1)*total M (fun i => loW z 0 H f (B i))+
    downW z H T*weighted n M B f at c
  have bound := Nat.le_trans c (Nat.add_le_add_left (Nat.mul_le_mul_left _ avg) _)
  rw [Nat.add_mul (z+1) T,Nat.add_mul,Nat.mul_assoc (z+1),Nat.mul_assoc T,
    Nat.mul_left_comm (downW z H T) T] at bound
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right bound) (Nat.zero_lt_succ _)

theorem center_classes {d : Nat} {R : Board → Nat} (r : Roster (Regular n) M B) (h : lip n f)
    (avg : weighted n M B f ≤ T*readers n M B)
    (right : ∀ A, Regular n A → R A=0 ∨ (R A=1 ∧ T+d≤f A)) (p : 0<z) :
    (z^2)^(n*n)*((z+1)^d*(tallyB M B R*readers n M B)) ≤
      (z^2+1)^(n*n)*(M*(M*z^d)) := by
  let H := T+d
  have X : (z+1)^H*tallyB M B R ≤ total M (fun j => hiW z 0 H f (B j)) := by
    apply tally_le r
    intro A a
    rcases right _ a with zero|⟨one,high⟩
    · exact .inl zero
    exact .inr ⟨one,hi_full _ (show 0+H≤f A by dsimp only [H];omega)⟩
  have Y := jensen (H:=H) (Nat.le_add_right _ _) avg z
  have bill := moment r (hi_slow h) (lo_slow h) (fun A _ => diagonal z 0 H f A)
  have paid := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul X Y)) bill
  have worth : downW z H T=(z+1)^d*z^T := by
    unfold downW up
    rw [show H-T=d by dsimp only [H];omega,show H-d=T by dsimp only [H];omega]
  rw [worth,show z^H=z^T*z^d from Nat.pow_add _ _ _] at paid
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (show 0<z+1 by omega) (n:=H))
    (Nat.pow_pos p (n:=T)))
  simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using paid
end BoardSpread
#print axioms BoardSpread.jensen
#print axioms BoardSpread.center_classes
