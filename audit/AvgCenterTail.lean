-- SPDX-License-Identifier: MIT
-- 以合法盘的实际均值为中心。指数不等式中使用全体盘的总权重，代价只有常数因子四。
import AvgJensen
import AvgExtend
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n M z k t d T : Nat} {B : Nat → Board} {f R F : Board → Nat}

theorem cut_center (r : Roster (Regular n) M B) (h : lip n f)
    (avg : weighted n M B f≤T*readers n M B)
    (right : ∀ A, Regular n A → R A=0 ∨ (R A=1 ∧ T+z*(2*t+k)≤f A))
    (p : 0<z) (room : n*n≤t*z^2) :
    2^k*(tallyB M B R*readers n M B) ≤ M*M := by
  let d := z*(2*t+k)
  let a := (z^2)^(n*n)
  let x := tallyB M B R*readers n M B
  have bill := center_classes r h avg right p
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


theorem centered (hn : 5≤n) (r : Roster (Regular n) M B) (h : lip n f)
    (right : ∀ A, Regular n A → R A=0 ∨ (R A=1 ∧
      weighted n M B f + readers n M B*(z*(2*t+k))<readers n M B*f A))
    (p : 0<z) (room : n*n≤t*z^2) :
    2^k*tallyB M B R ≤ 4*readers n M B := by
  let W := readers n M B
  have eq : 2*W=M := half_all hn r
  by_cases zero : W=0
  · have m : M=0 := by omega
    rw [m];simp [tallyB,total,readers]
  let S := weighted n M B f
  let T := S/W+1
  have w : 0<W := by omega
  have mod := Nat.mod_add_div S W
  have lim := Nat.mod_lt S w
  have avg : weighted n M B f≤T*readers n M B := by
    change S≤(S/W+1)*W
    rw [Nat.mul_comm,Nat.mul_succ];omega
  have q : ∀ A, Regular n A → R A=0 ∨ (R A=1 ∧ T+z*(2*t+k)≤f A) := by
    intro A a
    rcases right _ a with v|⟨v,hg⟩
    · exact .inl v
    right
    refine ⟨v,?_⟩
    change S+W*(z*(2*t+k))<W*f A at hg
    have small : W*(S/W+z*(2*t+k))<W*f A := by rw [Nat.mul_add];omega
    have strict : S/W+z*(2*t+k)<f A := by
      by_cases e : f A≤S/W+z*(2*t+k)
      · exact False.elim (Nat.not_lt_of_le (Nat.mul_le_mul_left _ e) small)
      omega
    dsimp only [T];omega
  have upper := cut_center r h avg q p room
  apply remove_right _ w
  rw [Nat.mul_assoc 4,Nat.mul_assoc (2^k)]
  refine Nat.le_trans upper (Nat.le_of_eq ?_)
  change M*M=4*(W*W)
  rw [←eq,Nat.mul_mul_mul_comm]
end BoardSpread
#print axioms BoardSpread.centered
