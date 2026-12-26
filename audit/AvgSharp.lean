-- SPDX-License-Identifier: MIT
-- 对数因子也可进入异常指数。这里只使用整数除法和正整数刻度。
import AvgPowerTail
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n M y a b v D : Nat} {B : Nat → Board}

def cap (n D y e v : Nat) := 2*D+1+132000*n*(y^e*v)

theorem scale_tail (hn : 5≤n) (r : Roster (Regular n) M B)
    (avg : weighted n M B (opt n)≤weighted n M B (rawMD n)+readers n M B*D)
    (pos : 0<y) (bound : n≤y^a) (sub : b≤a)
    (vp : 0<v) (vs : v≤y^(a-b)) :
    2^(y^(2*b)*v^2)*weighted n M B (fun A =>
      if rawMD n A+cap n D y (a+b) v<opt n A then 1 else 0) ≤ 8*readers n M B := by
  let z := y^(a-b)/v+1
  have e := Nat.mod_add_div (y^(a-b)) v
  have m := Nat.mod_lt (y^(a-b)) vp
  have lo : y^(a-b)≤v*z := by dsimp only [z];rw [Nat.mul_succ];omega
  have hi : v*z≤2*y^(a-b) := by dsimp only [z];rw [Nat.mul_succ];omega
  have room : n*n≤y^(2*b)*v^2*z^2 := by
    have x : n*n≤y^(2*b)*(y^(a-b))^2 := by
      rw [←Nat.pow_mul,←Nat.pow_add,show 2*b+(a-b)*2=a+a by omega,Nat.pow_add]
      exact Nat.mul_le_mul bound bound
    rw [Nat.mul_assoc,←Nat.mul_pow]
    exact Nat.le_trans x (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 2))
  let t := y^(2*b)*v^2
  have shape : z*(2*t+t)≤3*(2*(y^(a+b)*v)) := by
    have j := Nat.mul_le_mul_left (3*(y^(2*b)*v)) hi
    rw [show 2*t+t=3*t by omega,show a+b=2*b+(a-b) by omega,Nat.pow_add]
    simpa only [t,Nat.pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using j
  have diff : spare n (z*(2*t+t))≤132000*n*(y^(a+b)*v) := by
    have x := spare_le n (2*(y^(a+b)*v)) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos pos) vp))
    have c : spare n (z*(2*t+t))≤spare n (3*(2*(y^(a+b)*v))) := by
      unfold spare
      exact Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ shape) _))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ shape))
    refine Nat.le_trans c (Nat.le_trans x (Nat.le_of_eq ?_))
    rw [Nat.mul_left_comm (66000*n) 2,←Nat.mul_assoc 2 (66000*n),←Nat.mul_assoc 2 66000]
  have base := average_tail hn r avg (Nat.zero_lt_succ _) room t
  refine Nat.le_trans (Nat.mul_le_mul_left _ (weighted_limit ?_)) base
  intro A _
  unfold cap
  change (if rawMD n A + (2*D+1+132000*n*(y^(a+b)*v)) < opt n A then 1 else 0) ≤
    (if rawMD n A + (2*D+1+spare n (z*(2*t+t))) < opt n A then 1 else 0)
  split <;> split <;> omega

def logWidth (y : Nat) := y.log2+1

theorem log_small (pos : 0<y) : logWidth y≤y := by
  have h : 2^y.log2≤y := (Nat.le_log2 (Nat.ne_of_gt pos)).mp (Nat.le_refl _)
  have f (j : Nat) : j+1≤2^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ];omega
  exact Nat.le_trans (f _) h

theorem log_both (hn : 0<n) (pos : 0<y) (bound : n≤y^a) (q : a≠0) :
    n.log2+1≤a*logWidth y := by
  have l := (Nat.log2_lt (Nat.ne_of_gt pos)).mp (Nat.lt_succ_self y.log2)
  have pow : y^a<(2^(y.log2.succ))^a := by
    cases a with
    | zero => exact False.elim (q rfl)
    | succ a =>
      rw [Nat.pow_succ,Nat.pow_succ (2^(y.log2.succ))]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left l (Nat.pow_pos pos))
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt l) _))
  rw [←Nat.pow_mul,Nat.mul_comm] at pow
  exact (Nat.log2_lt (Nat.ne_of_gt hn)).mpr (Nat.lt_of_le_of_lt bound pow)

theorem sharp (hn : 5≤n) (r : Roster (Regular n) M B)
    (avg : weighted n M B (opt n)≤weighted n M B (rawMD n)+readers n M B*D)
    (pos : 0<y) (bound : n≤y^20) :
    2^(y^16*(logWidth y)^10)*weighted n M B (fun A =>
      if rawMD n A+cap n D y 28 ((logWidth y)^5)<opt n A then 1 else 0) ≤ 8*readers n M B := by
  have s : (logWidth y)^5≤y^(20-8) := Nat.le_trans (Nat.pow_le_pow_left (log_small pos) 5)
    (Nat.pow_le_pow_right pos (by decide))
  have x := scale_tail (b:=8) hn r avg pos bound (by decide)
    (Nat.pow_pos (show 0<logWidth y from Nat.zero_lt_succ _) (n:=5)) s
  rw [←Nat.pow_mul (logWidth y)] at x
  exact x
end BoardSpread
#print axioms BoardSpread.scale_tail
#print axioms BoardSpread.sharp
