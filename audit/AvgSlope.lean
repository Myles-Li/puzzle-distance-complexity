-- SPDX-License-Identifier: MIT
-- 指数权函数在整数切点的支撑直线。用于把浓度中心直接取为合法盘的真实均值。
import AvgWeights
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {z H a b T g : Nat}

def downW (z H a : Nat) := BoardSpread.up z H (H-a)

theorem down_mono (z H : Nat) (le : a≤b) : downW z H b≤downW z H a :=
  up_mono (by omega) (Nat.sub_le _ _)

theorem drop (z : Nat) (h : a<H) :
    (z+1)*downW z H a = (z+1)*downW z H (a+1)+downW z H a := by
  have e := up_one (z:=z) (a:=H-(a+1)) (d:=H) (by omega)
  rw [show H-(a+1)+1=H-a by omega] at e
  change z*downW z H a=(z+1)*downW z H (a+1) at e
  rw [Nat.succ_mul,e]

theorem lower_support (z : Nat) (h : T≤H) (e : a+g=T) :
    (z+1+T)*downW z H T ≤ (z+1)*downW z H a+a*downW z H T := by
  induction g generalizing a with
  | zero => simp only [Nat.add_zero] at e;subst a;rw [Nat.add_mul];exact Nat.le_refl _
  | succ g ih =>
    have step := ih (a:=a+1) (by omega)
    have mono := down_mono z H (show a≤T by omega)
    have u := drop (a:=a) (H:=H) z (by omega)
    rw [Nat.succ_mul a] at step
    omega

theorem upper_support (z : Nat) (h : a≤H) (e : T+g=a) :
    (z+1+T)*downW z H T ≤ (z+1)*downW z H a+a*downW z H T := by
  induction g generalizing a with
  | zero => simp only [Nat.add_zero] at e;subst a;rw [Nat.add_mul];exact Nat.le_refl _
  | succ g ih =>
    have step := ih (a:=a-1) (by omega) (by omega)
    have mono := down_mono z H (show T≤a-1 by omega)
    have u := drop (a:=a-1) (H:=H) z (by omega)
    rw [show a-1+1=a by omega] at u
    have plus : a*downW z H T = (a-1)*downW z H T+downW z H T := by
      rw [←Nat.succ_mul,show (a-1).succ=a by omega]
    omega

theorem tangent (z : Nat) (h : T≤H) (p : a≤H) :
    (z+1+T)*downW z H T ≤ (z+1)*downW z H a+a*downW z H T := by
  by_cases lo : a≤T
  · exact lower_support (g:=T-a) _ h (by omega)
  exact upper_support (g:=a-T) _ p (by omega)
end BoardSpread
#print axioms BoardSpread.tangent
